module

public import ZkLeanVM.Terminal.Transcript

@[expose] public section

/-!
# The two encodings of field elements at the Solidity boundary

The transcript is a byte string of little-endian words. An extension in the
ABI instead occupies the top 160 bits of a big-endian uint256. Neither decoder
reduces a non-canonical coefficient modulo the field characteristic.
-/

namespace ZkSolidity.Codec

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

def field (n : Nat) : Option F := if h : n < P then some ⟨n, h⟩ else none

def little (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

def transcript : List UInt8 → Option (List F)
  | [] => some []
  | a :: b :: c :: d :: rest => do
    let x ← field (little a b c d)
    pure (x :: (← transcript rest))
  | _ => none

def pack (x : EF) : Nat :=
  x.c0.val * 2 ^ 224 + x.c1.val * 2 ^ 192 + x.c2.val * 2 ^ 160 +
  x.c3.val * 2 ^ 128 + x.c4.val * 2 ^ 96

def unpack (word : Nat) : Option EF := do
  if word % 2 ^ 96 ≠ 0 then none
  else
    let x₀ ← field (word / 2 ^ 224)
    let x₁ ← field (word / 2 ^ 192 % 2 ^ 32)
    let x₂ ← field (word / 2 ^ 160 % 2 ^ 32)
    let x₃ ← field (word / 2 ^ 128 % 2 ^ 32)
    let x₄ ← field (word / 2 ^ 96 % 2 ^ 32)
    pure ⟨x₀, x₁, x₂, x₃, x₄⟩

theorem field_val {n : Nat} {x : F} (ok : field n = some x) : x.val = n := by
  unfold field at ok
  split at ok <;> cases ok
  rfl

theorem little_bytes {a b c d : UInt8} {x : F}
    (ok : field (little a b c d) = some x) : leBytes x = [a,b,c,d] := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  rw [leBytes, show List.range 4 = [0,1,2,3] from rfl, field_val ok, little]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    change _ % 256 = _ <;> omega

theorem transcript_bytes {bytes : List UInt8} {xs : List F}
    (ok : transcript bytes = some xs) : xs.flatMap leBytes = bytes := by
  match bytes with
  | [] => cases ok; rfl
  | [_] | [_,_] | [_,_,_] => cases ok
  | a :: b :: c :: d :: rest =>
    rw [transcript] at ok
    obtain ⟨x, hx, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys, hy, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [List.flatMap_cons, little_bytes hx, transcript_bytes hy]
    rfl

theorem unpack_exact {word : Nat} {x : EF} (ok : unpack word = some x) :
    pack x = word := by
  unfold unpack at ok
  split at ok
  · cases ok
  rename_i low
  obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, hb, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c, hc, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d, hd, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e, he, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp only [pack, field_val ha, field_val hb, field_val hc, field_val hd, field_val he]
  omega

theorem unpack_pack (x : EF) : unpack (pack x) = some x := by
  have ha := x.c0.isLt
  have hb := x.c1.isLt
  have hc := x.c2.isLt
  have hd := x.c3.isLt
  have he := x.c4.isLt
  unfold P at ha hb hc hd he
  have f (z : F) : field z.val = some z := by simp [field, z.isLt]
  rw [unpack, ite_eq_right (by unfold pack; omega),
    show pack x / 2 ^ 224 = x.c0.val by unfold pack; omega,
    show pack x / 2 ^ 192 % 2 ^ 32 = x.c1.val by unfold pack; omega,
    show pack x / 2 ^ 160 % 2 ^ 32 = x.c2.val by unfold pack; omega,
    show pack x / 2 ^ 128 % 2 ^ 32 = x.c3.val by unfold pack; omega,
    show pack x / 2 ^ 96 % 2 ^ 32 = x.c4.val by unfold pack; omega,
    f, f, f, f, f]
  rfl

end ZkSolidity.Codec
