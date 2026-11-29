import Mathlib

/-!
# Rare distances in square grids

In the integer grid from 0 to L in both coordinates, at least J+1 distinct
positive distances occur at most (L+1)^2 times among unordered pairs
whenever 16 J^2 < 2 L. The proof counts ordered pairs by squared distance.
-/

namespace RareDistances.SquareGrid

/-- Near the diameter, the only absolute displacement with this squared length
is the given diagonal displacement. -/
theorem unique_diagonal (L j x y : ℤ)
    (hL : 0 < L) (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L)
    (hsmall : 16 * j ^ 2 < 2 * L)
    (h : x ^ 2 + y ^ 2 = 2 * (L - j) ^ 2) :
    x = L - j ∧ y = L - j := by
  let d := L - x
  let e := L - y
  have hd : 0 ≤ d ∧ d ≤ L := by dsimp [d]; omega
  have he : 0 ≤ e ∧ e ≤ L := by dsimp [e]; omega
  have hdiff : 2 * L * (d + e - 2*j) = d^2 + e^2 - 2*j^2 := by
    dsimp [d, e]
    linear_combination -h
  have dcap : d^2 ≤ L*d := by nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr hd.2)]
  have ecap : e^2 ≤ L*e := by nlinarith [mul_nonneg he.1 (sub_nonneg.mpr he.2)]
  have hsum : d+e ≤ 4*j := by
    by_contra! hf
    have hmul := mul_pos hL (sub_pos.mpr hf)
    nlinarith only [hmul, hdiff, dcap, ecap, sq_nonneg j]
  have hbound : d^2 + e^2 ≤ 16*j^2 := by
    nlinarith only [mul_nonneg hd.1 he.1,
      mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ 4*j+(d+e) by omega)]
  have hzero : d + e - 2*j = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hm := mul_nonneg (show 0 ≤ 2*L by omega)
        (show 0 ≤ -(d+e-2*j)-1 by omega)
      nlinarith only [hm, hdiff, hsmall, sq_nonneg d, sq_nonneg e, sq_nonneg j]
    · have hm := mul_nonneg (show 0 ≤ 2*L by omega)
        (show 0 ≤ d+e-2*j-1 by omega)
      nlinarith only [hm, hdiff, hbound, hsmall, sq_nonneg j]
  have hsquares : d^2 + e^2 = 2*j^2 := by rw [hzero, mul_zero] at hdiff; omega
  have hzd := congrArg (fun a : ℤ => d*a) hzero
  have hze := congrArg (fun a : ℤ => e*a) hzero
  have hzj := congrArg (fun a : ℤ => j*a) hzero
  simp only [mul_zero] at hzd hze hzj
  have hdsq : (d-j)^2 = 0 := by
    nlinarith only [hsquares, hzd, hze, hzj]
  have hdj : d = j := by
    rw [pow_two, mul_eq_zero, or_self, sub_eq_zero] at hdsq
    exact hdsq
  dsimp [d, e] at hdj hzero
  omega

abbrev Point := ℕ × ℕ

def grid (L : ℕ) : Finset Point :=
  (Finset.range (L+1)).product (Finset.range (L+1))

theorem grid_card (L : ℕ) : (grid L).card = (L+1)^2 := by
  simp [grid, pow_two]

def squaredDistance (p q : Point) : ℕ :=
  (Nat.dist p.1 q.1)^2 + (Nat.dist p.2 q.2)^2

def pairsAt (L s : ℕ) : Finset (Point × Point) :=
  ((grid L).product (grid L)).filter fun pq => squaredDistance pq.1 pq.2 = s

/-- Squared lengths realised by a positive number of unordered pairs and at most
the number of points in the square. For positive squared lengths, each unordered
pair gives two ordered pairs, hence the factor of two. -/
def rareSquaredDistances (L : ℕ) : Finset ℕ :=
  (((grid L).product (grid L)).image fun pq => squaredDistance pq.1 pq.2).filter
    fun s => 0 < s ∧ (pairsAt L s).card ≤ 2*(L+1)^2

private theorem le_of_grid {L : ℕ} {p : Point} (hp : p ∈ grid L) :
    p.1 ≤ L ∧ p.2 ≤ L := by
  simpa [grid, Nat.lt_succ_iff] using hp

private theorem dist_le_grid {L x y : ℕ} (hx : x ≤ L) (hy : y ≤ L) :
    Nat.dist x y ≤ L := by
  rw [Nat.dist]
  omega

private theorem min_add_dist (x y : ℕ) :
    min x y + Nat.dist x y = max x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.dist_eq_sub_of_le h]
    omega
  · rw [min_eq_right h, max_eq_left h, Nat.dist_eq_sub_of_le_right h]
    omega

private theorem orientation_injective {k a b c d : ℕ}
    (hab : Nat.dist a b = k) (hcd : Nat.dist c d = k)
    (hlt : (a < b) ↔ (c < d)) (hmin : min a b = min c d) :
    a = c ∧ b = d := by
  have hm₁ := min_add_dist a b
  have hm₂ := min_add_dist c d
  by_cases h : a < b
  · have h' := hlt.mp h
    simp [min_eq_left (Nat.le_of_lt h), min_eq_left (Nat.le_of_lt h'),
      max_eq_right (Nat.le_of_lt h), max_eq_right (Nat.le_of_lt h'), hab, hcd] at hm₁ hm₂ hmin
    omega
  · have h' : ¬c < d := fun q => h (hlt.mpr q)
    have hb : b ≤ a := by omega
    have hd : d ≤ c := by omega
    simp [min_eq_right hb, min_eq_right hd, max_eq_left hb, max_eq_left hd,
      hab, hcd] at hm₁ hm₂ hmin
    omega

theorem diagonal_pairs_card (L j : ℕ) (hjL : j ≤ L) (hsmall : 16*j^2 < 2*L) :
    (pairsAt L (2*(L-j)^2)).card ≤ 4*(j+1)^2 := by
  classical
  let outcomes := (Finset.univ : Finset (Bool × Bool)).product
    ((Finset.range (j+1)).product (Finset.range (j+1)))
  let enc := fun pq : Point × Point =>
    ((decide (pq.1.1 < pq.2.1), decide (pq.1.2 < pq.2.2)),
      (min pq.1.1 pq.2.1, min pq.1.2 pq.2.2))
  have hdispl (pq : Point × Point) (hpq : pq ∈ pairsAt L (2*(L-j)^2)) :
      Nat.dist pq.1.1 pq.2.1 = L-j ∧ Nat.dist pq.1.2 pq.2.2 = L-j := by
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
    have hp' := le_of_grid hp
    have hq' := le_of_grid hq
    have dx := dist_le_grid hp'.1 hq'.1
    have dy := dist_le_grid hp'.2 hq'.2
    have heq := (Finset.mem_filter.mp hpq).2
    unfold squaredDistance at heq
    have hL : (0:ℤ) < (L:ℤ) := by exact_mod_cast (show 0 < L by omega)
    have vz := unique_diagonal (L:ℤ) (j:ℤ)
      (Nat.dist pq.1.1 pq.2.1 : ℤ) (Nat.dist pq.1.2 pq.2.2 : ℤ)
      hL ⟨by positivity, by exact_mod_cast dx⟩
      ⟨by positivity, by exact_mod_cast dy⟩ (by exact_mod_cast hsmall) (by
        rw [← Nat.cast_sub hjL]
        exact_mod_cast heq)
    rw [← Nat.cast_sub hjL] at vz
    exact_mod_cast vz
  have hmaps : ∀ pq ∈ pairsAt L (2*(L-j)^2), enc pq ∈ outcomes := by
    intro pq hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
    obtain ⟨hpx,hpy⟩ := le_of_grid hp
    obtain ⟨hqx,hqy⟩ := le_of_grid hq
    obtain ⟨dx,dy⟩ := hdispl pq hpq
    have hx := min_add_dist pq.1.1 pq.2.1
    have hy := min_add_dist pq.1.2 pq.2.2
    rw [dx] at hx
    rw [dy] at hy
    have hmx := max_le hpx hqx
    have hmy := max_le hpy hqy
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_range.mpr (by dsimp [enc]; omega)
    · exact Finset.mem_range.mpr (by dsimp [enc]; omega)
  have hinj : Set.InjOn enc ↑(pairsAt L (2*(L-j)^2)) := by
    intro a ha b hb he
    have d₁ := hdispl a ha
    have d₂ := hdispl b hb
    have hcmp₁ : (a.1.1 < a.2.1) ↔ (b.1.1 < b.2.1) := by
      have hh := congrArg (fun x => x.1.1) he
      by_cases h₁ : a.1.1 < a.2.1 <;> by_cases h₂ : b.1.1 < b.2.1 <;>
        simp [enc, h₁, h₂] at hh ⊢
    have hcmp₂ : (a.1.2 < a.2.2) ↔ (b.1.2 < b.2.2) := by
      have hh := congrArg (fun x => x.1.2) he
      by_cases h₁ : a.1.2 < a.2.2 <;> by_cases h₂ : b.1.2 < b.2.2 <;>
        simp [enc, h₁, h₂] at hh ⊢
    have hm₁ := congrArg (fun x => x.2.1) he
    have hm₂ := congrArg (fun x => x.2.2) he
    obtain ⟨hx₁,hx₂⟩ := orientation_injective d₁.1 d₂.1 hcmp₁ hm₁
    obtain ⟨hy₁,hy₂⟩ := orientation_injective d₁.2 d₂.2 hcmp₂ hm₂
    exact Prod.ext (Prod.ext hx₁ hy₁) (Prod.ext hx₂ hy₂)
  have hc := Finset.card_le_card_of_injOn enc hmaps hinj
  simpa [outcomes, pow_two, mul_assoc] using hc

theorem diagonal_is_rare (L j : ℕ) (hjL : j < L) (hsmall : 16*j^2 < 2*L)
    (hbudget : 4*(j+1)^2 ≤ 2*(L+1)^2) :
    2*(L-j)^2 ∈ rareSquaredDistances L := by
  have hpos : 0 < L-j := Nat.sub_pos_of_lt hjL
  refine Finset.mem_filter.mpr ⟨?_, by positivity, (diagonal_pairs_card L j hjL.le hsmall).trans hbudget⟩
  refine Finset.mem_image.mpr ⟨((0,0),(L-j,L-j)), ?_, ?_⟩
  · have hLsub : L-j < L+1 := by omega
    simp [grid, hLsub]
  · simp [squaredDistance, Nat.dist, two_mul]

/-- When \(16J^2<2L\), the square grid has at least \(J+1\) rare distances. -/
theorem many_rare_distances (L J : ℕ) (hsmall : 16*J^2 < 2*L) :
    J+1 ≤ (rareSquaredDistances L).card := by
  have hJL : 2*J < L := by
    have hsq := Nat.le_mul_self J
    nlinarith only [hsmall, hsq]
  have hsmall' (j : ℕ) (hj : j ≤ J) : 16*j^2 < 2*L := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)) hsmall
  have hm : ∀ j ∈ Finset.range (J+1), (fun j => 2*(L-j)^2) j ∈ rareSquaredDistances L := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hratio : 2*(j+1) ≤ L+1 := by omega
    apply diagonal_is_rare L j (by omega) (hsmall' j hj')
    have hsq := Nat.pow_le_pow_left hratio 2
    nlinarith only [hsq, sq_nonneg ((L+1:ℕ):ℤ)]
  have hinj : Set.InjOn (fun j : ℕ => 2*(L-j)^2) ↑(Finset.range (J+1)) := by
    intro a ha b hb heq
    have haa : a ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hbb : b ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    change 2*(L-a)^2 = 2*(L-b)^2 at heq
    have hsq : (L-a)^2 = (L-b)^2 := by omega
    have hz : L-a = L-b := (Nat.pow_left_injective (by decide : 2 ≠ 0)) hsq
    omega
  simpa using Finset.card_le_card_of_injOn (fun j : ℕ => 2*(L-j)^2) hm hinj

/-- The number of rare distances in a square grid tends to infinity as its side grows. -/
theorem arbitrarily_many_rare_distances (M : ℕ) :
    ∀ L ≥ 8*M^2+1, M+1 ≤ (rareSquaredDistances L).card := by
  intro L hL
  exact many_rare_distances L M (by omega)

end RareDistances.SquareGrid

#print axioms RareDistances.SquareGrid.many_rare_distances
#print axioms RareDistances.SquareGrid.arbitrarily_many_rare_distances
