import SK323End
import SK303End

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


open Erdos366.Skeleton.ShortRows Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.GainLink.Packet
variable {M : ℕ} (R : Slots E M) (D : Mesh) (i : S) (h σ τ r : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem cyclic324 (g k : Gal(E/ℚ)) : R.label (g*k) = R.label (k*g) := by
  have h := R.product g k
  rw [Nat.mul_comm] at h
  exact (h.trans (R.product k g).symm).eq_of_lt_of_lt (R.lt _) (R.lt _)

omit [IsGalois ℚ E] in
theorem orbit324 (g : Gal(E/ℚ)) : R.label (r*g*r⁻¹*h) = R.label (g*h) := by
  have hc := cyclic324 R (r*g) r⁻¹
  rw [inv_mul_cancel_left] at hc
  have hm := R.product (r*g*r⁻¹) h
  rw [hc] at hm
  exact (hm.trans (R.product g h).symm).eq_of_lt_of_lt (R.lt _) (R.lt _)

omit [IsGalois ℚ E] in
theorem rotate324 (hs : singled323 R (d.scalar i) h)
    (hc : σ*h⁻¹ = r*(τ*h⁻¹)*r⁻¹) :
    moved303 d D i σ τ r := by
  intro φ m _
  let g := φ⁻¹*τ*h⁻¹
  have e : (r*φ*r⁻¹)⁻¹*σ = r*g*r⁻¹*h := by
    have e' : σ = r*(τ*h⁻¹)*r⁻¹*h := by rw [← hc]; group
    rw [e']
    unfold g
    group
  have f : φ⁻¹*τ = g*h := by unfold g; group
  rw [port249,port249,e,f]
  apply hs _ _ (orbit324 R h r g)
  simp only [mul_eq_right]
  constructor
  · intro hh
    calc
      g = r⁻¹ * (r*g*r⁻¹) * r := by group
      _ = 1 := by rw [hh]; group
  · intro hh
    rw [hh]
    group

theorem good324 (F : Family E) (hD : partition d D)
    (hs : singled323 R (d.scalar i) h)
    (hc : ∃ r : Gal(E/ℚ), σ*h⁻¹ = r*(chosen278 d F D hD i*h⁻¹)*r⁻¹)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ element249 D (port249 d D i σ) η (Real.exp δ) j) := by
  obtain ⟨r,hr⟩ := hc
  have he := rotate324 d R D i h σ _ r hs hr
  obtain ⟨a,ha,H⟩ := rowRotations303 d F D hD hη
  refine ⟨a,ha,fun δ hδ => ?_⟩
  obtain ⟨gap,hg⟩ := H δ hδ
  refine ⟨gap,fun B W => ?_⟩
  obtain ⟨t,ht,hw⟩ := hg B W
  refine ⟨t,ht,fun j hj => ?_⟩
  obtain ⟨k,hk,hk',he'⟩ := hw j hj
  exact ⟨k,hk,hk',he' i σ ⟨r,he⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cyclic324
#print axioms Erdos366.Skeleton.Neutral.orbit324
#print axioms Erdos366.Skeleton.Neutral.rotate324
#print axioms Erdos366.Skeleton.Neutral.good324
