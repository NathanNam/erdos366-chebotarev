import SK213Combined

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


open scoped BigOperators
omit [IsGalois ℚ E]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y F : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {J : Sector} {a b : ℝ}
  (R : Read L (fun _ => A)) (S T : Read L (fun _ => B))
  (U : X → 𝓞 E) (z : Y → 𝓞 E) {p : ℕ} (hp : p ≠ 0)
  (r : X → F) (est : (E →+* ℂ) → F → ℂ) (μ : (E →+* ℂ) → ℂ)

include hp in
/-- The contribution of one literal coordinate in a sweep. Prior
readings may be arbitrarily dependent on the packet variables. The
fresh list is deducted by its actual cost above the fresh prior. -/
theorem coordinate213
    (hr : ∀ t t', r t = r t' → (p : 𝓞 E) ∣ U t - U t')
    (s : (E →+* ℂ) → ℝ) (hab : a ≤ b) (hs : ∀ σ, 0 ≤ s σ)
    (ht : ∀ σ, A.Typed J (residue213 U p r est σ)) (hz : B.Typed J z)
    (hU : ∀ σ, (𝔼 t, ‖residue213 U p r est σ t‖^2) ≤ Real.exp (s σ)^2)
    (hZ : ∀ σ : E →+* ℂ, (𝔼 t, ‖σ (z t) - μ σ‖^2) ≤ Real.exp (s σ)^2)
    (hu : Read.tap (up a) (fun _ => U) ≤ R)
    (hn : Read.tap (up a) (fun _ => z) ≤ S)
    (htop : Read.tap (up b) (fun _ => r) ≤ R)
    (hT : T.right (fun _ => A) ≤ prior213 R S ⊔ Read.tap (up b) (fun _ => plus213 U z p)) :
    (R ⊔ Read.tap (up b) (fun _ => U)).cost - R.cost ≤
      Asymptotic.const u (J.mass*(b-a)* ∑ σ, (s σ + Real.log 2 + 7)) -
        ((S ⊔ T).cost - S.cost) := by
  have hh := rounded213 U z hp r est μ L hr s hab hs ht hz hU hZ
  have he := hh.mono le_rfl (sup_le (bottom213 R S U z p a hu hn)
    (left213 R S r b htop))
  have hc := (he.sup_left (prior213 R S)).cost
  rw [sup_idem] at hc
  exact le_sub_iff_add_le.mpr ((noise213 R S T U z p b hT).trans (sub_le_iff_le_add'.mpr hc))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coordinate213
