import L4.All

/-! Negative controls: the L4 checkers reject corrupted certificates. -/
namespace Hadamard256.L4

def flip (s : String) : String :=
  String.mk (match s.toList with | c :: cs => (if c = '+' then '-' else '+') :: cs | [] => [])

/-- One sign flipped in the first Williamson word of order 92. -/
theorem neg_flip92 : L4Check.checkAbel 92 1 23
    (L4Check.parseWords (flip (D92.headD "") :: D92.tail)) = false := by native_decide

/-- Wrong order. -/
theorem neg_order92 : L4Check.checkAbel 96 1 23 (L4Check.parseWords D92) = false := by native_decide

/-- A bordered certificate is not a plain GS certificate (its autocorrelation is -4, not 0). -/
theorem neg_kind668 : L4Check.checkAbel 664 1 166 (L4Check.parseWords D668) = false := by native_decide

/-- One sign flipped in a bordered word of order 668. -/
theorem neg_flip668 : L4Check.checkBord 668 1 166
    (L4Check.parseWords (flip (D668.headD "") :: D668.tail)) = false := by native_decide

/-- A non-cyclic certificate read with the wrong factorisation (Z_1 × Z_3703 instead of Z_23 × Z_161). -/
theorem neg_group14812 : L4Check.checkAbel 14812 1 3703 (L4Check.parseWords D14812) = false := by
  native_decide

end Hadamard256.L4
