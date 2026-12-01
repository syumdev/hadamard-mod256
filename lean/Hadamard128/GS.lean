import Hadamard128.Tensor

/-!
# Lemma A, part 1: the Goethals–Seidel array over a commutative ring

The array (sign convention of the source / `construct.gs_array`):
```
[ a,    -bR,   -cR,   -dR ]
[ bR,    a,   -dᵀR,   cᵀR ]
[ cR,   dᵀR,   a,    -bᵀR ]
[ dR,  -cᵀR,  bᵀR,    a   ]
```
If `R² = 1`, `Rᵀ = R`, `X R = R Xᵀ` for `X ∈ {a,b,c,d}`, the eight matrices `a,…,d,aᵀ,…,dᵀ`
commute pairwise, and `a aᵀ + b bᵀ + c cᵀ + d dᵀ = m I`, then `H Hᵀ = m I`.
Applied with entries in `ZMod M`, "commute" means "commute mod M".
-/

open Matrix

namespace Hadamard128

variable {α : Type*} [CommRing α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The 16 blocks of the GS array. -/
def gsBlocks (a b c d R : Matrix ι ι α) (p q : Fin 4) : Matrix ι ι α :=
  if p = 0 then (if q = 0 then a else if q = 1 then -(b * R) else if q = 2 then -(c * R) else -(d * R))
  else if p = 1 then (if q = 0 then b * R else if q = 1 then a else if q = 2 then -(dᵀ * R) else cᵀ * R)
  else if p = 2 then (if q = 0 then c * R else if q = 1 then dᵀ * R else if q = 2 then a else -(bᵀ * R))
  else (if q = 0 then d * R else if q = 1 then -(cᵀ * R) else if q = 2 then bᵀ * R else a)

/-- The GS array as a matrix indexed by `Fin 4 × ι` (block row, row within block). -/
def gsArray (a b c d R : Matrix ι ι α) : Matrix (Fin 4 × ι) (Fin 4 × ι) α :=
  fun p q => gsBlocks a b c d R p.1 q.1 p.2 q.2

lemma gsArray_gram_apply (a b c d R : Matrix ι ι α) (p q : Fin 4) (x y : ι) :
    (gsArray a b c d R * (gsArray a b c d R)ᵀ) (p, x) (q, y)
      = (∑ r, gsBlocks a b c d R p r * (gsBlocks a b c d R q r)ᵀ) x y := by
  simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, transpose_apply, gsArray]

theorem gs_gram (a b c d R : Matrix ι ι α) (m : α)
    (hRR : R * R = 1) (hRt : Rᵀ = R)
    (haR : a * R = R * aᵀ) (hbR : b * R = R * bᵀ) (hcR : c * R = R * cᵀ) (hdR : d * R = R * dᵀ)
    (hcomm : ∀ X ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)),
      ∀ Y ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)), X * Y = Y * X)
    (hsum : a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ = m • 1) :
    gsArray a b c d R * (gsArray a b c d R)ᵀ = m • 1 := by
  set S : Set (Matrix ι ι α) := {a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} with hS
  have hc : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X := hcomm
  have hc' : ∀ X ∈ S, ∀ Y ∈ S, ∀ W : Matrix ι ι α, X * (Y * W) = Y * (X * W) := by
    intro X hX Y hY W; rw [← Matrix.mul_assoc, hc X hX Y hY, Matrix.mul_assoc]
  -- pushing R to the left
  have tR : ∀ X : Matrix ι ι α, X * R = R * Xᵀ → Xᵀ * R = R * X := by
    intro X hX
    calc Xᵀ * R = R * (R * Xᵀ) * R := by rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
      _ = R * (X * R) * R := by rw [hX]
      _ = R * X := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hRR, Matrix.mul_one]
  have pushW : ∀ X Y : Matrix ι ι α, X * R = R * Y → ∀ W, X * (R * W) = R * (Y * W) := by
    intro X Y h W; rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hRRW : ∀ W : Matrix ι ι α, R * (R * W) = W := by
    intro W; rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
  have haR' := tR a haR
  have hbR' := tR b hbR
  have hcR' := tR c hcR
  have hdR' := tR d hdR
  have c_ba : b * a = a * b := hc _ (by simp [S]) _ (by simp [S])
  have w_ba : ∀ W : Matrix ι ι α, b * (a * W) = a * (b * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_ca : c * a = a * c := hc _ (by simp [S]) _ (by simp [S])
  have w_ca : ∀ W : Matrix ι ι α, c * (a * W) = a * (c * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_da : d * a = a * d := hc _ (by simp [S]) _ (by simp [S])
  have w_da : ∀ W : Matrix ι ι α, d * (a * W) = a * (d * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_ata : aᵀ * a = a * aᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_ata : ∀ W : Matrix ι ι α, aᵀ * (a * W) = a * (aᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_bta : bᵀ * a = a * bᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_bta : ∀ W : Matrix ι ι α, bᵀ * (a * W) = a * (bᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_cta : cᵀ * a = a * cᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_cta : ∀ W : Matrix ι ι α, cᵀ * (a * W) = a * (cᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dta : dᵀ * a = a * dᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_dta : ∀ W : Matrix ι ι α, dᵀ * (a * W) = a * (dᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_cb : c * b = b * c := hc _ (by simp [S]) _ (by simp [S])
  have w_cb : ∀ W : Matrix ι ι α, c * (b * W) = b * (c * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_db : d * b = b * d := hc _ (by simp [S]) _ (by simp [S])
  have w_db : ∀ W : Matrix ι ι α, d * (b * W) = b * (d * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_atb : aᵀ * b = b * aᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_atb : ∀ W : Matrix ι ι α, aᵀ * (b * W) = b * (aᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_btb : bᵀ * b = b * bᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_btb : ∀ W : Matrix ι ι α, bᵀ * (b * W) = b * (bᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_ctb : cᵀ * b = b * cᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_ctb : ∀ W : Matrix ι ι α, cᵀ * (b * W) = b * (cᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dtb : dᵀ * b = b * dᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_dtb : ∀ W : Matrix ι ι α, dᵀ * (b * W) = b * (dᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dc : d * c = c * d := hc _ (by simp [S]) _ (by simp [S])
  have w_dc : ∀ W : Matrix ι ι α, d * (c * W) = c * (d * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_atc : aᵀ * c = c * aᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_atc : ∀ W : Matrix ι ι α, aᵀ * (c * W) = c * (aᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_btc : bᵀ * c = c * bᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_btc : ∀ W : Matrix ι ι α, bᵀ * (c * W) = c * (bᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_ctc : cᵀ * c = c * cᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_ctc : ∀ W : Matrix ι ι α, cᵀ * (c * W) = c * (cᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dtc : dᵀ * c = c * dᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_dtc : ∀ W : Matrix ι ι α, dᵀ * (c * W) = c * (dᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_atd : aᵀ * d = d * aᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_atd : ∀ W : Matrix ι ι α, aᵀ * (d * W) = d * (aᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_btd : bᵀ * d = d * bᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_btd : ∀ W : Matrix ι ι α, bᵀ * (d * W) = d * (bᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_ctd : cᵀ * d = d * cᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_ctd : ∀ W : Matrix ι ι α, cᵀ * (d * W) = d * (cᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dtd : dᵀ * d = d * dᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_dtd : ∀ W : Matrix ι ι α, dᵀ * (d * W) = d * (dᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_btat : bᵀ * aᵀ = aᵀ * bᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_btat : ∀ W : Matrix ι ι α, bᵀ * (aᵀ * W) = aᵀ * (bᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_ctat : cᵀ * aᵀ = aᵀ * cᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_ctat : ∀ W : Matrix ι ι α, cᵀ * (aᵀ * W) = aᵀ * (cᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dtat : dᵀ * aᵀ = aᵀ * dᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_dtat : ∀ W : Matrix ι ι α, dᵀ * (aᵀ * W) = aᵀ * (dᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_ctbt : cᵀ * bᵀ = bᵀ * cᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_ctbt : ∀ W : Matrix ι ι α, cᵀ * (bᵀ * W) = bᵀ * (cᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dtbt : dᵀ * bᵀ = bᵀ * dᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_dtbt : ∀ W : Matrix ι ι α, dᵀ * (bᵀ * W) = bᵀ * (dᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have c_dtct : dᵀ * cᵀ = cᵀ * dᵀ := hc _ (by simp [S]) _ (by simp [S])
  have w_dtct : ∀ W : Matrix ι ι α, dᵀ * (cᵀ * W) = cᵀ * (dᵀ * W) := hc' _ (by simp [S]) _ (by simp [S])
  have b00 : (∑ r, gsBlocks a b c d R 0 r * (gsBlocks a b c d R 0 r)ᵀ) = m • (1 : Matrix ι ι α) := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b01 : (∑ r, gsBlocks a b c d R 0 r * (gsBlocks a b c d R 1 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b02 : (∑ r, gsBlocks a b c d R 0 r * (gsBlocks a b c d R 2 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b03 : (∑ r, gsBlocks a b c d R 0 r * (gsBlocks a b c d R 3 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b10 : (∑ r, gsBlocks a b c d R 1 r * (gsBlocks a b c d R 0 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b11 : (∑ r, gsBlocks a b c d R 1 r * (gsBlocks a b c d R 1 r)ᵀ) = m • (1 : Matrix ι ι α) := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b12 : (∑ r, gsBlocks a b c d R 1 r * (gsBlocks a b c d R 2 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b13 : (∑ r, gsBlocks a b c d R 1 r * (gsBlocks a b c d R 3 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b20 : (∑ r, gsBlocks a b c d R 2 r * (gsBlocks a b c d R 0 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b21 : (∑ r, gsBlocks a b c d R 2 r * (gsBlocks a b c d R 1 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b22 : (∑ r, gsBlocks a b c d R 2 r * (gsBlocks a b c d R 2 r)ᵀ) = m • (1 : Matrix ι ι α) := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b23 : (∑ r, gsBlocks a b c d R 2 r * (gsBlocks a b c d R 3 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b30 : (∑ r, gsBlocks a b c d R 3 r * (gsBlocks a b c d R 0 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b31 : (∑ r, gsBlocks a b c d R 3 r * (gsBlocks a b c d R 1 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b32 : (∑ r, gsBlocks a b c d R 3 r * (gsBlocks a b c d R 2 r)ᵀ) = 0 := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have b33 : (∑ r, gsBlocks a b c d R 3 r * (gsBlocks a b c d R 3 r)ᵀ) = m • (1 : Matrix ι ι α) := by
    simp only [gsBlocks, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp only [
      transpose_mul, transpose_neg, transpose_transpose, hRt, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, haR, hbR, hcR, hdR, haR', hbR', hcR', hdR',
      pushW _ _ haR, pushW _ _ hbR, pushW _ _ hcR, pushW _ _ hdR,
      pushW _ _ haR', pushW _ _ hbR', pushW _ _ hcR', pushW _ _ hdR', hRRW, hRR, Matrix.mul_one,
      c_ba, w_ba, c_ca, w_ca, c_da, w_da, c_ata, w_ata, c_bta, w_bta, c_cta, w_cta, c_dta, w_dta, c_cb, w_cb, c_db, w_db, c_atb, w_atb, c_btb, w_btb, c_ctb, w_ctb, c_dtb, w_dtb, c_dc, w_dc, c_atc, w_atc, c_btc, w_btc, c_ctc, w_ctc, c_dtc, w_dtc, c_atd, w_atd, c_btd, w_btd, c_ctd, w_ctd, c_dtd, w_dtd, c_btat, w_btat, c_ctat, w_ctat, c_dtat, w_dtat, c_ctbt, w_ctbt, c_dtbt, w_dtbt, c_dtct, w_dtct]
    first
    | (rw [← hsum]; done)
    | (rw [← hsum]; abel1)
    | abel1
  have blocks : ∀ p q : Fin 4, (∑ r, gsBlocks a b c d R p r * (gsBlocks a b c d R q r)ᵀ)
      = if p = q then m • (1 : Matrix ι ι α) else 0 := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact b00
    · exact b01
    · exact b02
    · exact b03
    · exact b10
    · exact b11
    · exact b12
    · exact b13
    · exact b20
    · exact b21
    · exact b22
    · exact b23
    · exact b30
    · exact b31
    · exact b32
    · exact b33
  ext ⟨p, x⟩ ⟨q, y⟩
  rw [gsArray_gram_apply, blocks]
  by_cases hpq : p = q
  · subst hpq; simp [Matrix.smul_apply, Matrix.one_apply]
  · simp [hpq, Matrix.smul_apply, Matrix.one_apply]

end Hadamard128
