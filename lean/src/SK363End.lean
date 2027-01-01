import SK363Support
import SK363Nonzero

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1400000
variable (U : S → S → Prop) (w : S → S → ℕ)
  {q : P → Profile (Aut E)} {f : S → Profile (Aut E)} (F : Global366.SlotEnergy.Component.Plan x y n q f)
  (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b)

include hu in
omit [IsGalois ℚ E] in
theorem adapt363 (f' : S → Profile (Aut E)) (p : Equiv.Perm S)
    (hp : ∀ s, U s (p s)) (hf : ∀ s, f' s g u = f (p s) g u)
    (r C : Option S → ℕ) (hr : Function.Injective r)
    (hc : ∀ a d, U a d → C (some a) = C (some d))
    (hco : ∀ a d, C a < C d → F.r a < F.r d)
    (hsym : ∀ t, r none < r t → C none < C t)
    (hfol : ∀ s t, r (some s) < r (block t) →
       C (some s) < C (block t) ∨ ∃ a, t = (.inr a : Coord n S) ∧ f' s g u ≤ f' a g u)
    (h : ∀ (τ : E →ₐ[ℚ] ℂ) a, a < univ.sup (fun i => q i g u) →
      ∀ (e : Pairing (fun i => q i g u) (finalOrders f n g u) (a+1))
        (d : Pairing (fun i => q i g u) (finalOrders f' n g u) (a+1)),
      ‖τ (rawDet F.old x y F.c F.d g _ _ _ e)‖ ≤
        ‖τ (rawDet (mix354 U w ∘ F.old) x y F.c F.d g _ _ _ d)‖) :
    Adapted (priorities n r) (mix354 U w ∘ F.old) (fun i => q i g u)
      (monomials S n x y F.c F.d g).row (finalOrders f' n g u) := by
  intro a ha
  let o := finalOrders f' n g u
  let d := active355 p a (final356 g f f' p hf n)
  have he : ∀ i, C (block (d i).val) = C (block i.val) := by
    rintro ⟨(t|s),_⟩
    · rfl
    · exact (hc s (p s) (hp s)).symm
  refine graded362 U w F g u hu a ha o d r C hr
    (support363 U w F g u hu a ha o d C hc hco he) hsym (fun _ _ => rfl) ?_
    (nonzero363 F g u hu a ha _ o h)
  intro s hs t ht
  rcases hfol s t ht with hh|⟨i,rfl,hi⟩
  · exact Or.inl hh
  · exact Or.inr ⟨i,rfl,le_trans hs hi⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.adapt363
