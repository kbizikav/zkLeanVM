module

public import ZkEvm.Parts
public import ZkEvm.Growth
public import ZkEvm.Alloc
public import ZkLeanVM.Tables

@[expose] public section

/-! The execution AIR uses fourteen output words and two three-element operand arrays. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def airExec := noAt airDispatch 13

def airValues (m : Machine) := m.load 64#256 + 64#256
def airFlags (m : Machine) := airValues m + 480#256
def airOperands (m : Machine) := airFlags m + 96#256

theorem Evl.arr {M : Machine} {e V : Word} {cap : ℕ} {vals : List Word} (h : Evl M e V cap vals)
    (hl : vals.length = cap) : Arr M V vals :=
  ⟨by rw [h.len, hl], by have := h.fits; omega, h.elems⟩

/-- The last of sixteen. -/
theorem getLastD16 : ∀ {bs : List EF}, bs.length = 16 → bs.getLastD 0 = bs.getD 15 0
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

structure AirSt (m M : Machine) (out : List Word) : Prop where
  low : 672 ≤ free m
  high : free m + 736 < 2 ^ 64
  frame : Growth m M 736
  eval : Evl M (m.load 64#256) (airValues m) 14 out

variable {M T : Machine} {out : List Word}

theorem AirSt.top (s : AirSt m M out) : free M = free m + 736 :=
  s.frame.free_eq (by have := s.high; omega)

theorem AirSt.positions (s : AirSt m M out) :
    (airValues m).toNat = free m + 64 ∧ (airFlags m).toNat = free m + 544 ∧
    (airOperands m).toNat = free m + 640 := by
  have lim := s.high
  have addr : (m.load 64#256).toNat = free m := rfl
  have v : (airValues m).toNat = free m + 64 := toNat_addLit (by omega)
  have a : (airFlags m).toNat = free m + 544 := by
    rw [airFlags, toNat_addLit (by omega), v]
  exact ⟨v, a, by rw [airOperands, toNat_addLit (by omega), a]⟩

theorem AirSt.slot (s : AirSt m M out) {p : Word} (lo : 96 ≤ p.toNat) (hi : p.toNat + 32 ≤ free m) :
    M.load p = m.load p := s.frame.read lo hi

theorem AirSt.input (s : AirSt m M out) {p : Word} {xs : List EF}
    (arr : Arr m p (xs.map packed))
    (room : 96 ≤ p.toNat ∧ p.toNat + 32 + 32 * xs.length ≤ free m) :
    Arr M p (xs.map packed) :=
  arr_kept arr room.1 (B := free m) (by rw [List.length_map]; exact room.2)
    (fun i hi ne => s.frame.kept i ne (by omega))

def AirKept (m M T : Machine) : Prop :=
  ∀ i, ¬(free m + 32 ≤ i ∧ i < free m + 64) →
    ¬(free m + 96 ≤ i ∧ i < free m + 544) → T.byte i = M.byte i

theorem AirSt.write (s : AirSt m M out) {xs : List Word}
    (ev : Evl T (m.load 64#256) (airValues m) 14 xs)
    (keep : ∀ i, ¬((m.load 64#256).toNat + 32 ≤ i ∧ i < (m.load 64#256).toNat + 64) →
      ¬((airValues m).toNat + 32 ≤ i ∧ i < (airValues m).toNat + 32 + 32 * 14) →
      T.byte i = M.byte i) : AirSt m T xs ∧ AirKept m M T := by
  have low := s.low
  have addr : (m.load 64#256).toNat = free m := rfl
  have pos := s.positions.1
  have same : AirKept m M T := fun i h1 h2 => keep i (by omega) (by omega)
  refine ⟨⟨low, s.high, ⟨?_, ?_⟩, ev⟩, same⟩
  · have := c64
    exact (load_kept (fun i lo hi => same i (by omega) (by omega))).trans s.frame.next
  · intro i ne old
    exact (same i (by omega) (by omega)).trans (s.frame.kept i ne old)

theorem AirSt.emit (s : AirSt m M out) (w : Word) (room : out.length < 14) :
    AirSt m (emitConstraint M (m.load 64#256) w) (out ++ [w]) ∧
    AirKept m M (emitConstraint M (m.load 64#256) w) := by
  obtain ⟨ev, keep⟩ := s.eval.emit w room
  exact s.write ev keep

theorem AirSt.store (s : AirSt m M out) {p : Word} (w : Word)
    (lo : free m + 544 ≤ p.toNat) (hi : p.toNat + 32 ≤ free m + 736) :
    AirSt m (M.store p w) out := by
  have lim := s.high
  have low := s.low
  have addr : (m.load 64#256).toNat = free m := rfl
  have pos := s.positions.1
  have idx : (m.load 64#256 + 32#256).toNat = free m + 32 := toNat_addLit (by omega)
  refine ⟨low, lim, s.frame.write w (by omega) (by omega) hi,
    ⟨?_, ?_, ?_, s.eval.fits, s.eval.apart, s.eval.le, fun j hj => ?_⟩⟩
  · rw [Machine.load_store_ne _ _ (by omega), s.eval.ptr]
  · rw [Machine.load_store_ne _ _ (by omega), s.eval.len]
  · rw [Machine.load_store_ne _ _ (by omega), s.eval.idx]
  · have bound := s.eval.le
    have off := elem_toNat (p := airValues m) (j := j) (by omega)
    rw [Machine.load_store_ne _ _ (by omega)]
    exact s.eval.elems j hj

end ZkEvm
