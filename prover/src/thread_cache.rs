//! Allocator for the wasm build. std's wasm allocator is one spin lock around dlmalloc: with
//! a dozen threads building small vectors, they spend most of their time waiting for it (a
//! third of the terminal node's proving time, measured). This keeps freed small blocks in
//! per-thread lists, so most small allocations never take the lock.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;

/// Size classes 16 B, 32 B, ..., 32 KiB; larger or over-aligned blocks go to the system.
const CLASSES: usize = 12;
const ALIGN: usize = 16;
/// Blocks kept per class and thread. A thread that only frees what others allocate would
/// otherwise collect them without bound.
const MAX_KEPT: usize = 4096;

struct Bins(UnsafeCell<[(*mut u8, usize); CLASSES]>);

thread_local! {
    // Const-initialized and without a destructor: touching it never allocates.
    static BINS: Bins = const { Bins(UnsafeCell::new([(std::ptr::null_mut(), 0); CLASSES])) };
}

fn class(layout: Layout) -> Option<usize> {
    let class = (layout.size().max(ALIGN).next_power_of_two().trailing_zeros() - ALIGN.trailing_zeros()) as usize;
    (layout.align() <= ALIGN && class < CLASSES).then_some(class)
}

fn block(class: usize) -> Layout {
    Layout::from_size_align(ALIGN << class, ALIGN).unwrap()
}

pub struct ThreadCache;

// SAFETY: a cached block has the size and alignment of its class, which cover every layout of
// that class; a free block stores the next one in its first word; the lists are thread-local.
unsafe impl GlobalAlloc for ThreadCache {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some(class) = class(layout) else { return unsafe { System.alloc(layout) } };
        BINS.with(|bins| unsafe {
            let (head, kept) = &mut (*bins.0.get())[class];
            if head.is_null() {
                return System.alloc(block(class));
            }
            let taken = *head;
            *head = *taken.cast::<*mut u8>();
            *kept -= 1;
            taken
        })
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let Some(class) = class(layout) else { return unsafe { System.dealloc(ptr, layout) } };
        BINS.with(|bins| unsafe {
            let (head, kept) = &mut (*bins.0.get())[class];
            if *kept == MAX_KEPT {
                return System.dealloc(ptr, block(class));
            }
            *ptr.cast::<*mut u8>() = *head;
            *head = ptr;
            *kept += 1;
        })
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if class(layout).is_none() {
            return unsafe { System.alloc_zeroed(layout) };
        }
        let ptr = unsafe { self.alloc(layout) };
        if !ptr.is_null() {
            unsafe { ptr.write_bytes(0, layout.size()) };
        }
        ptr
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_layout = Layout::from_size_align(new_size, layout.align()).unwrap();
        match (class(layout), class(new_layout)) {
            (None, None) => unsafe { System.realloc(ptr, layout, new_size) },
            (Some(old), Some(new)) if old == new => ptr,
            _ => unsafe {
                let moved = self.alloc(new_layout);
                if !moved.is_null() {
                    moved.copy_from_nonoverlapping(ptr, layout.size().min(new_size));
                    self.dealloc(ptr, layout);
                }
                moved
            },
        }
    }
}
