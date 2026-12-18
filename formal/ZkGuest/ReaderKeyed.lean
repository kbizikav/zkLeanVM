module

public import ZkGuest.ReaderSlot

@[expose] public section

/-! The keyed LogUp columns in the three guest register banks. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def keyed (m : Memory) (fp : F) (base : ℕ) (keys : List ℕ) :=
  keys.map fun i => (i, fieldAt m fp (base + i))

private theorem zip_keyed {base : ℕ} {keys : List ℕ} {vs : List EF}
    (eq : keys.map (fun i => fieldAt m fp (base + i)) = vs) :
    keys.zip vs = keyed m fp base keys := by
  subst vs
  induction keys with
  | nil => rfl
  | cons head tail ih =>
    simp only [keyed, List.map_cons, List.zip_cons_cons] at *
    rw [ih]

private theorem joined {a b c d : List EF} (h : a = c) (k : b = d) : a ++ b = c ++ d := by
  rw [h, k]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem execution_known
    (p2 : Rec2.Post Poseidon.permute m fp)
    (p3 : Rec3.Post Poseidon.permute m fp) :
    (tableKeys executionTable).zip (execValues m fp) =
      keyed m fp 358 (tableKeys executionTable) := by
  rw [execution_keys]
  have v0 := ptrRow p2 69 13
  have v1 := ptrRow p2 122 2
  have v2 := ptrRow p3 8 2
  have v3 := ptrRow p3 39 2
  apply zip_keyed
  exact joined v0 (joined v1 (joined v2 v3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem extension_known
    (p3 : Rec3.Post Poseidon.permute m fp)
    (p4 : Rec4.Post Poseidon.permute m fp)
    (p5 : Rec5.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp) :
    (tableKeys extensionTable).zip (extValues m fp) =
      keyed m fp 468 (tableKeys extensionTable) := by
  rw [extension_keys]
  have v0 := ptrRow p3 96 2
  have v1 := ptrRow p3 124 1
  have v2 := ptrRow p4 19 1
  have v3 := ptrRow p4 50 1
  have v4 := ptrRow p4 81 1
  have v5 := ptrRow p4 115 2
  have v6 := ptrRow p5 5 1
  have v7 := ptrRow p5 36 1
  have v8 := ptrRow p5 67 1
  have v9 := ptrRow p5 98 1
  have v10 := ptrRow p5 132 2
  have v11 := ptrRow p6 19 1
  have v12 := ptrRow p6 50 1
  have v13 := ptrRow p6 81 1
  have v14 := ptrRow p6 112 1
  apply zip_keyed
  have part0 := joined v0 (joined v1 (joined v2 (joined v3 v4)))
  have part1 := joined v5 (joined v6 (joined v7 (joined v8 v9)))
  have part2 := joined v10 (joined v11 (joined v12 (joined v13 v14)))
  exact joined part0 (joined part1 part2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem poseidon_known
    (p7 : Rec7.Post Poseidon.permute m fp)
    (p8 : Rec8.Post Poseidon.permute m fp)
    (p9 : Rec9.Post Poseidon.permute m fp)
    (p10 : Rec10.Post Poseidon.permute m fp)
    (p11 : Rec11.Post Poseidon.permute m fp)
    (p12 : Rec12.Post Poseidon.permute m fp)
    (p13 : Rec13.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) :
    (tableKeys poseidonTable).zip (permValues m fp) =
      keyed m fp 578 (tableKeys poseidonTable) := by
  rw [poseidon_keys]
  have v0 := ptrRow p7 32 2
  have v1 := ptrRow p7 60 1
  have v2 := ptrRow p7 91 1
  have v3 := ptrRow p7 122 1
  have v4 := ptrRow p8 22 2
  have v5 := ptrRow p8 50 1
  have v6 := ptrRow p8 81 1
  have v7 := ptrRow p8 112 1
  have v8 := ptrRow p9 8 2
  have v9 := ptrRow p9 36 1
  have v10 := ptrRow p9 67 1
  have v11 := ptrRow p9 98 1
  have v12 := ptrRow p9 129 1
  have v13 := ptrRow p10 19 1
  have v14 := ptrRow p10 50 1
  have v15 := ptrRow p10 81 1
  have v16 := ptrRow p10 115 2
  have v17 := ptrRow p11 5 1
  have v18 := ptrRow p11 36 1
  have v19 := ptrRow p11 67 1
  have v20 := ptrRow p11 98 1
  have v21 := ptrRow p11 129 1
  have v22 := ptrRow p12 19 1
  have v23 := ptrRow p12 50 1
  have v24 := ptrRow p12 81 1
  have v25 := ptrRow p12 112 1
  have v26 := ptrRow p13 5 1
  have v27 := ptrRow p13 36 1
  have v28 := ptrRow p13 67 1
  have v29 := ptrRow p13 98 1
  have v30 := ptrRow p13 129 1
  have v31 := ptrRow p14 19 1
  apply zip_keyed
  have part0 := joined v0 (joined v1 (joined v2 v3))
  have part1 := joined v4 (joined v5 (joined v6 v7))
  have part2 := joined v8 (joined v9 (joined v10 (joined v11 (joined v12 (joined v13 (joined v14 v15))))))
  have part3 := joined v16 (joined v17 (joined v18 (joined v19 (joined v20 (joined v21 (joined v22 v23))))))
  have part4 := joined v24 (joined v25 (joined v26 (joined v27 (joined v28 (joined v29 (joined v30 v31))))))
  exact joined part0 (joined part1 (joined part2 (joined part3 part4)))

end ZkGuest.Reader
