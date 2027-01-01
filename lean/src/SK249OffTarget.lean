import SK249Table

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows

/-- Pair the automorphism sum with its right translate by an automorphism
moving the mark. At least one summand in each pair pays the full mesh mass. -/
theorem offTarget249 (D : Mesh) (g : Gal(E/ℚ)) (hn : 0 < n) (he : Even n)
    (hx : Nonrational x y) (hD : partition d D) :
    2/3 ≤ target249 D (off249 x y D g) := by
  have hm : ∃ τ : Gal(E/ℚ), τ (x / y) ≠ x / y := by
    by_contra! h
    obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (x/y)).mpr h
    exact hx.2 r ((div_eq_iff hx.1).mp (by simpa using hr.symm))
  obtain ⟨τ,hτ⟩ := hm
  have hy (φ : Gal(E/ℚ)) : φ y ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hx.1
  have hd (φ : Gal(E/ℚ)) (h : g x * φ y = g y * φ x) : g (x/y) = φ (x/y) := by
    rw [map_div₀, map_div₀, div_eq_div_iff (hy g) (hy φ), h, mul_comm]
  let F (φ : Gal(E/ℚ)) : ℝ := ∑ m ∈ Finset.range D.N,
    (off249 x y D g φ m : ℝ) * (1/D.z m - 1/D.z (m+1))
  have hf (φ : Gal(E/ℚ)) :
      F φ = if g x * φ y = g y * φ x then 0 else 4/3 := by
    by_cases h : g x * φ y = g y * φ x
    · simp [F,off249,h]
    · simp only [F,off249,ite_eq_right h]
      exact mesh221 d D hn he hD
  have hpair (φ : Gal(E/ℚ)) : (4:ℝ)/3 ≤ F φ + F (φ*τ) := by
    rw [hf, hf]
    split
    · rename_i h
      have hr : g x * (φ*τ) y ≠ g y * (φ*τ) x := by
        intro h'
        exact hτ (φ.injective ((hd (φ*τ) h').symm.trans (hd φ h)))
      rw [ite_eq_right hr,zero_add]
    · split <;> norm_num
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun φ _ => hpair φ)
  have hs' : (∑ φ, F (φ*τ)) = ∑ φ, F φ := Equiv.sum_comp (Equiv.mulRight τ) F
  rw [Finset.sum_add_distrib, hs', Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, nsmul_eq_mul] at hs
  have hk : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  change 2/3 ≤ (∑ φ, F φ) / (Module.finrank ℚ E : ℝ)
  rw [le_div_iff₀ hk]
  linarith only [hs]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offTarget249
