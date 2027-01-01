import SK1703Span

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


open Erdos366.BatchGate Erdos366.RingGate Finset
open OAI.NumberTheory.Beal.Profile
open scoped NumberField
set_option maxHeartbeats 730000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable {K : Type} [Field K] [NumberField K] {v₀ : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v₀ κ) {Ω : Type} [Finite Ω] [Nonempty Ω] {D : Env Ω}
    {N : ℕ} {A B : Type} [Fintype A] [Fintype B] {v : FinPlace E}

theorem residueEndpoints1703 {M : Matrix (Fin N) (Letters A B) (𝓞 E)}
    {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) (Extra A) (𝓞 E)}
    {H : ℝ} {h : Fin N → ℝ} {j : Fin N}
    {b : Module.Basis (Fin N) (rf186 v) (Fin N → rf186 v)} {w : Fin N → ℝ}
    (hs : attached1653 v M R U H h j b w)
    (X : Letters A B → Ω → 𝓞 E) (Y : Extra A → Ω → 𝓞 E) (base : ℝ)
    (Vf Vr : Read Z.series (fun _ => D)) :
    let Hrow := fun i y => (∑ x, (R*M) i x * X x y) + ∑ z, U i z * Y z y
    (∀ i, Read.tap (up (base+h i)) (fun _ => Hrow i) ≤ Vf) →
    (∀ z, Read.tap (up (base+H)) (fun _ => Y z) ≤ Vf) →
    (∀ i, Read.tap (up (base+(H-h i))) (fun _ => Hrow i) ≤ Vr) →
    ∀ i, (Read.tap (up (base+w i)) (fun _ y => ∑ k, b i k * residueMap v (Hrow k y)) ≤ Vf) ∧
      Read.tap (up (base+(H-h i))) (fun _ y => ∑ k, b i k * residueMap v (Hrow k y)) ≤ Vr := by
  intro Hrow hF hY hR i
  have fr := (hs.1 i).2.2.2.1
  have rr := (hs.1 i).2.2.2.2.1
  unfold Erdos366.Skeleton.Depths.forward at fr
  unfold Erdos366.Skeleton.Depths.reverse at rr
  constructor
  · refine spanTap1703 Z v _ Hrow (base+w i) Vf (b i) fr ?_
    rintro r (⟨hr,hw⟩|⟨k,rfl,hw⟩)
    · exact blankTap1703 Z v M R U X Y r hr base (w i) H Vf hw hY
    · exact pointTap1703 Z v Hrow k base (w i) (h k) Vf hw (hF k)
  · refine spanTap1703 Z v _ Hrow (base+(H-h i)) Vr (b i) rr ?_
    rintro _ ⟨k,rfl,hw⟩
    exact pointTap1703 Z v Hrow k base (H-h i) (H-h k) Vr hw (hR k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residueEndpoints1703
