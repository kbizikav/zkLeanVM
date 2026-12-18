module

public import ZkGuest.ReaderLookup

@[expose] public section

/-! The compiled lookup loop has one straight-line path for a fresh address and one for an offset. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

scoped macro "plainPair " w:ident p:ident j:num : term =>
  `(let a := afterFacts $p $j
    copied_pair $w a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (by rw [add_assoc]; rfl))

scoped macro "offsetPair " w:ident i:num addr:term:max p:ident j:num : term =>
  `(let a := afterFacts $p $j
    indexed_pair $w $i $addr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
      a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 (by rw [add_assoc]; rfl))

/-- The split between generated postconditions can fall just after the prefix call. -/
scoped macro "rowWeight " h:num idx:num p:ident j:num out:term:max : term =>
  `(let a := afterFacts $p $j
    prefix_at ($idx * 2 ^ $h) $h (by decide) (by decide) a.1 a.2.1 a.2.2.1
      (by first | exact a.2.2.2.1 | exact a.2.2.2) $out)

scoped macro "rowSum " w:ident tag:num width:num weight:term:max prev:term:max
    cols:term:max p:ident j:num last:term:max : term =>
  `(let a := afterFacts $p $j
    let b := a.2.2.2.2.2
    add_lookup (n := $width) $w $tag (by decide) (by decide) $weight $prev a.1 $cols
      a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 b.1 b.2.1 b.2.2.1 b.2.2.2.1 $last)

variable {m : Memory} {fp : F}

def rowCells (m : Memory) (fp : F) (slot n : ℕ) : List EF :=
  efs m (cell m (fp + natToF slot)) n

def following (m : Memory) (fp : F) (address first : ℕ) (slots : List ℕ) : List Item :=
  slots.zipIdx first |>.map fun (slot, i) =>
    (1, [EF.ofBase (natToF i) + fieldAt m fp address, fieldAt m fp slot])

def memoryRows (m : Memory) (fp : F) (first : ℕ) (slots : List ℕ) : List Item :=
  (1, rowCells m fp first 2) :: following m fp first 1 slots

theorem accum_nil (a : EF × EF) (off h : ℕ) : a = a + subtotal m fp h off [] := by
  rw [subtotal, add_zero]

set_option maxRecDepth 4000 in
theorem code_values (w : Weights m fp) (p2 : Rec2.Post Poseidon.permute m fp) :
    efs m (cell m (fp + 1380)) 13 = rowCells m fp 1379 13 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, ptr,
    v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, _⟩ := afterFacts p2 69
  simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12,
    w.one, mul_one] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  change _ = efs m (cell m (fp + 1379)) 13
  rw [ptr]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  interval_cases i <;> norm_num [natToF_eq, add_assoc]
  exacts [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]

end ZkGuest.Reader
