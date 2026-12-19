module

public import ZkSolidity.Wire

@[expose] public section

/-!
# Memory layouts emitted by the Solidity front end

Fields are numbered in struct declaration order, recursing through static
arrays and structs. The two sides are derived independently from the writer
and reader assembly. The checks compare them using the generic wire lemma.
-/

namespace ZkSolidity.Wire

-- BEGIN solc (tools/gen_solidity.py)
def reply : Layout :=
  [.offset 1, .rel 1 31, .word 5, .word 6, .word 7, .word 8, .word 9, .word 10, .word 11,
   .word 12, .word 13, .word 14, .word 15, .word 16, .word 17, .word 18, .word 19, .word 20,
   .word 21, .word 22, .word 23, .word 24, .word 25, .word 26, .word 27, .word 28, .word 29,
   .rel 1 38, .rel 1 60, .rel 1 61, .rel 1 69, .offset 2, .word 4, .offset 4, .word 1, .word 2,
   .word 3, .block 0, .rel 38 40, .rel 38 50, .rel 40 45, .rel 40 46, .rel 40 47, .rel 40 48,
   .rel 40 49, .block 30, .block 31, .block 32, .block 33, .block 34, .rel 50 55, .rel 50 56,
   .rel 50 57, .rel 50 58, .rel 50 59, .block 35, .block 36, .block 37, .block 38, .block 39,
   .block 40, .word 41, .rel 61 66, .rel 61 67, .rel 61 68, .word 45, .block 42, .block 43,
   .block 44, .word 46, .rel 69 74, .rel 69 75, .rel 69 76, .word 50, .block 47, .block 48,
   .block 49]

def replyReads : List Path :=
  [⟨[0, 0, 0, 0], 0, .bytes⟩, ⟨[0, 0, 0], 1, .scalar⟩, ⟨[0, 0, 0], 2, .scalar⟩,
   ⟨[0, 0, 0], 3, .scalar⟩, ⟨[0, 0], 1, .scalar⟩, ⟨[0], 1, .scalar⟩, ⟨[0], 2, .scalar⟩,
   ⟨[0], 3, .scalar⟩, ⟨[0], 4, .scalar⟩, ⟨[0], 5, .scalar⟩, ⟨[0], 6, .scalar⟩,
   ⟨[0], 7, .scalar⟩, ⟨[0], 8, .scalar⟩, ⟨[0], 9, .scalar⟩, ⟨[0], 10, .scalar⟩,
   ⟨[0], 11, .scalar⟩, ⟨[0], 12, .scalar⟩, ⟨[0], 13, .scalar⟩, ⟨[0], 14, .scalar⟩,
   ⟨[0], 15, .scalar⟩, ⟨[0], 16, .scalar⟩, ⟨[0], 17, .scalar⟩, ⟨[0], 18, .scalar⟩,
   ⟨[0], 19, .scalar⟩, ⟨[0], 20, .scalar⟩, ⟨[0], 21, .scalar⟩, ⟨[0], 22, .scalar⟩,
   ⟨[0], 23, .scalar⟩, ⟨[0], 24, .scalar⟩, ⟨[0], 25, .scalar⟩, ⟨[0, 26, 0, 0], 0, .array⟩,
   ⟨[0, 26, 0, 1], 0, .array⟩, ⟨[0, 26, 0, 2], 0, .array⟩, ⟨[0, 26, 0, 3], 0, .array⟩,
   ⟨[0, 26, 0, 4], 0, .array⟩, ⟨[0, 26, 1, 0], 0, .array⟩, ⟨[0, 26, 1, 1], 0, .array⟩,
   ⟨[0, 26, 1, 2], 0, .array⟩, ⟨[0, 26, 1, 3], 0, .array⟩, ⟨[0, 26, 1, 4], 0, .array⟩,
   ⟨[0, 27], 0, .array⟩, ⟨[0, 28], 0, .scalar⟩, ⟨[0, 28, 1], 0, .array⟩,
   ⟨[0, 28, 2], 0, .array⟩, ⟨[0, 28, 3], 0, .array⟩, ⟨[0, 28], 4, .scalar⟩,
   ⟨[0, 29], 0, .scalar⟩, ⟨[0, 29, 1], 0, .array⟩, ⟨[0, 29, 2], 0, .array⟩,
   ⟨[0, 29, 3], 0, .array⟩, ⟨[0, 29], 4, .scalar⟩]

def evaluation : Layout :=
  [.word 0, .word 1, .word 2, .word 3, .word 4, .word 5, .word 6, .word 7, .word 8, .word 9,
   .word 10, .word 11, .word 12, .word 13, .word 14, .word 15, .word 16, .word 17, .word 18,
   .word 19, .word 20, .word 21, .rel 0 25, .rel 0 47, .rel 0 54, .rel 25 27, .rel 25 37,
   .rel 27 32, .rel 27 33, .rel 27 34, .rel 27 35, .rel 27 36, .block 22, .block 23, .block 24,
   .block 25, .block 26, .rel 37 42, .rel 37 43, .rel 37 44, .rel 37 45, .rel 37 46, .block 27,
   .block 28, .block 29, .block 30, .block 31, .word 32, .offset 5, .rel 47 53, .word 35,
   .word 36, .block 33, .block 34, .block 37]

def evaluationReads : List Path :=
  [⟨[], 0, .scalar⟩, ⟨[], 1, .scalar⟩, ⟨[], 2, .scalar⟩, ⟨[], 3, .scalar⟩, ⟨[], 4, .scalar⟩,
   ⟨[], 5, .scalar⟩, ⟨[], 6, .scalar⟩, ⟨[], 7, .scalar⟩, ⟨[], 8, .scalar⟩, ⟨[], 9, .scalar⟩,
   ⟨[], 10, .scalar⟩, ⟨[], 11, .scalar⟩, ⟨[], 12, .scalar⟩, ⟨[], 13, .scalar⟩,
   ⟨[], 14, .scalar⟩, ⟨[], 15, .scalar⟩, ⟨[], 16, .scalar⟩, ⟨[], 17, .scalar⟩,
   ⟨[], 18, .scalar⟩, ⟨[], 19, .scalar⟩, ⟨[], 20, .scalar⟩, ⟨[], 21, .scalar⟩,
   ⟨[22, 0, 0], 0, .array⟩, ⟨[22, 0, 1], 0, .array⟩, ⟨[22, 0, 2], 0, .array⟩,
   ⟨[22, 0, 3], 0, .array⟩, ⟨[22, 0, 4], 0, .array⟩, ⟨[22, 1, 0], 0, .array⟩,
   ⟨[22, 1, 1], 0, .array⟩, ⟨[22, 1, 2], 0, .array⟩, ⟨[22, 1, 3], 0, .array⟩,
   ⟨[22, 1, 4], 0, .array⟩, ⟨[23], 0, .scalar⟩, ⟨[23, 1], 0, .array⟩, ⟨[23, 2], 0, .array⟩,
   ⟨[23], 3, .scalar⟩, ⟨[23], 4, .scalar⟩, ⟨[24], 0, .array⟩]
-- END solc

theorem reply_correct : correct reply replyReads = true := by decide +kernel

theorem evaluation_correct : correct evaluation evaluationReads = true := by decide +kernel

theorem claim_round_trip (d : Data) {p : Path} {i : Nat} (h : (p,i) ∈ replyReads.zipIdx) :
    Sized d i p.kind → recover (encode reply d) p = some (field d i p.kind) :=
  round_trip reply_correct d h

theorem evaluation_round_trip (d : Data) {p : Path} {i : Nat} (h : (p,i) ∈ evaluationReads.zipIdx) :
    Sized d i p.kind → recover (encode evaluation d) p = some (field d i p.kind) :=
  round_trip evaluation_correct d h

end ZkSolidity.Wire
