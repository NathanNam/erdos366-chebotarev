import SK213Cost
import SK213MPredict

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
  {I Y F : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  [Fintype Y] [Nonempty Y]
  {A : Env ((i : I) → X i)} {B : Env Y} {J : Sector} {a b : ℝ}

/-- The fresh-noise sweep at one row coordinate of an independent
array. The cost constant does not involve the number of packets. -/
theorem sweep213 (R : Read L (fun _ => A)) (S T : Read L (fun _ => B))
    (U : (∀ i, X i) → 𝓞 E) (z : Y → 𝓞 E) {p : ℕ} (hp : p ≠ 0)
    (r : (∀ i, X i) → F) (hat : (E →+* ℂ) → F → ℂ) (μ : (E →+* ℂ) → ℂ)
    (D : (E →+* ℂ) → ℝ) (h : ℝ) (v : (E →+* ℂ) → I → ℂ)
    (f : (E →+* ℂ) → ∀ i, X i → ℂ) (w : I → ℝ)
    (hr : ∀ t t', r t = r t' → (p : 𝓞 E) ∣ U t - U t')
    (hid : ∀ (σ : E →+* ℂ) x, σ (U x) = hat σ (r x) + ∑ i, v σ i * f σ i (x i))
    (hv : ∀ σ, (∑ i, ‖v σ i‖^2 * (w i)^2) ≤ Real.exp (D σ)^2)
    (hf : ∀ σ i, (𝔼 x, ‖f σ i x‖^2) ≤ (w i * Real.exp h)^2)
    (hab : a ≤ b) (hs : ∀ σ, 0 ≤ D σ + h - Real.log p)
    (hu : A.Typed J U) (ht : A.Typed J r) (hz : B.Typed J z)
    (hZ : ∀ σ : E →+* ℂ, (𝔼 t, ‖σ (z t) - μ σ‖^2) ≤ Real.exp (D σ + h - Real.log p)^2)
    (h₀ : Read.tap (up a) (fun _ => U) ≤ R)
    (hn : Read.tap (up a) (fun _ => z) ≤ S)
    (htop : Read.tap (up b) (fun _ => r) ≤ R)
    (hT : T.right (fun _ => A) ≤ prior213 R S ⊔ Read.tap (up b) (fun _ => plus213 U z p)) :
    (R ⊔ Read.tap (up b) (fun _ => U)).cost - R.cost ≤
      Asymptotic.const u (J.mass*(b-a)* ∑ σ, (D σ + h - Real.log p + Real.log 2 + 7)) -
        ((S ⊔ T).cost - S.cost) := by
  refine coordinate213 R S T U z hp r (fun σ => predictor213 (v σ) (f σ) (hat σ) p)
    μ hr (fun σ => D σ + h - Real.log p) hab hs ?_ hz ?_ hZ h₀ hn htop hT
  · intro σ x y he
    unfold residue213
    rw [hu he,ht he]
  intro σ
  exact predicted213 (fun x => σ (U x)) r (v σ) (f σ) (hat σ) hp (hid σ) w
    (hv σ) (hf σ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sweep213
