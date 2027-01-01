import SK1514End
import SK266End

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


open Module Erdos366.MomentProof Erdos366.BatchGate

variable (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)

omit [IsGalois ℚ E] in
theorem prefixDvd1534 :
    ∀ᶠ G : ℕ in atTop, ∀ l ≤ G^40, ∀ i : ℕ,
      modulus pr l ∣ sourceH (primes1514 pr) (p₀ G) (denom1514 d)
        (Erdos366.WidthRange.x (denom1514 d) (p₀ G) G)
        (Erdos366.WidthRange.y (denom1514 d) G) i := by
  have hd := denomPos1514 d
  have hsame : (∏ q ∈ primes1514 pr, q) = ∏ q ∈ pr, q.val := by
    unfold primes1514
    rw [Finset.prod_image (by intro a _ b _ eq; exact Subtype.ext eq)]
  filter_upwards [eventually_ge_atTop (denom1514 d)] with G hG
  have hg := hd.trans_le hG
  have hy : G^40 ≤ Erdos366.WidthRange.y (denom1514 d) G := by
    have hpow : G^40 * denom1514 d ≤ G^99 := by
      calc
        _ ≤ G^40 * G := Nat.mul_le_mul_left _ hG
        _ = G^41 := (pow_succ _ 40).symm
        _ ≤ _ := Nat.pow_le_pow_right hg (by decide)
    unfold Erdos366.WidthRange.y
    apply Nat.le_floor
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast hpow
  intro l hl i
  unfold sourceH modulus
  rw [Finset.prod_pow,hsame]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ ((hl.trans hy).trans
    (Nat.le_mul_of_pos_right _ hd))) _

omit [IsGalois ℚ E] in
theorem transferBounds1534 (hs : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop,
      let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
      let d₀ := denom1514 d
      let x₀ := Erdos366.WidthRange.x d₀ (p₀ G) G
      let y₀ := Erdos366.WidthRange.y d₀ G
      let r := Erdos366.LeafScale.digits (finrank ℚ E) d₀ G
      0 < batch G ∧ r ≤ batch G ∧ (p₀ G).Prime ∧ Split E (p₀ G) ∧
        p₀ G ∉ primes1514 pr ∧ AboveAll s (p₀ G) ∧ G ≤ x₀ ∧
        ∀ i : ℕ, let H := sourceH (primes1514 pr) (p₀ G) d₀ x₀ y₀ i
        0 < H ∧ Erdos366.BatchGate.Covers s H ∧ (∀ v : ↥s, v.val.resPrime.val ^ Erdos366.BatchGate.power H v.val ∣ H) ∧
        ∀ l ≤ G^40, modulus pr l ∣ H := by
  have hq : PrimeSet (primes1514 pr) := by
    intro q h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact a.property
  filter_upwards [hs.2, (initial1514 d pr p₀ hs).2, prefixDvd1534 d pr p₀] with G h z div
  intro s d₀ x₀ y₀ r
  have he : 0 < finrank ℚ E := finrank_pos
  have hbatch : 0 < batch G := by exact_mod_cast batch_pos G
  have hr : r ≤ batch G := by
    have hle : d₀ ≤ 4 * finrank ℚ E * d₀ := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.mul_le_mul_left (batch G / (4 * finrank ℚ E * d₀)) hle).trans
      (Nat.div_mul_le_self _ _)
  have hout : p₀ G ∉ primes1514 pr := by
    intro hu
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hu
    exact h.2.2 a ha eq.symm
  refine ⟨hbatch,hr,h.1,h.2.1,hout,?_,z.1,?_⟩
  · intro v hv
    unfold s
    rw [mem_places,hv]
    exact Finset.mem_insert_self _ _
  · intro i H
    obtain ⟨U,hu,eq⟩ := source_width hq h.1.pos x₀ y₀ i d₀
    have hH : U^d₀ = H := eq
    have supp := supported_pow hu d₀
    rw [hH] at supp
    exact ⟨supp.1,support_cover E hq h.1 hout supp,
      fun v => Nat.ordProj_dvd H v.val.resPrime.val, fun l hl => div l hl i⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefixDvd1534
#print axioms Erdos366.Skeleton.Neutral.transferBounds1534
