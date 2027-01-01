import SK1672Codes
import SK1669Force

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


open MeasureTheory Finset OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.Action Erdos366.Rho Erdos366.SplitDigits
open Erdos366.Columns Erdos366
attribute [local instance] finite1672 nonempty1672
set_option maxRecDepth 17500
set_option maxHeartbeats 990000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {H : ℝ}
omit [IsGalois ℚ E]

theorem residue1674 (Q : Finset ℕ) (j : ℕ) (z : codes1672 v j Q → 𝓞 E)
    (hz : ∀ y, ∀ x : residueSlots1672 E Q, residueMap x.2.val (z y) = y (.inr x))
    (p : ℕ) (hp : ∀ x : residueSlots1672 E Q, residueMap x.2.val (p : 𝓞 E) ≠ 0)
    (R : Read Z.series (fun _ => A)) (U : X → 𝓞 E) (_hU : A.Typed I U)
    (t : residueSlots1672 E Q → ℝ) (ht : ∀ x, t x ≤ H)
    (hx : ∀ x, Read.tap (up (t x)) (fun _ y => residueMap x.2.val (U y)) ≤ R)
    (S₁ : Read Z.series (fun _ => Env.atom I (codes1672 v j Q))) :
    (Finset.univ.sup (fun x : residueSlots1672 E Q =>
        Read.tap (up (t x)) (fun _ y => y (.inr x))) :
        Read Z.series (fun _ => Env.atom I (codes1672 v j Q))).right (fun _ => A) ≤
      prior213 R S₁ ⊔ Read.tap (up H) (fun _ => plus213 U z p) := by
  refine Read.le_iff.mpr fun W y hy => World.sees_right.mpr ⟨hy.assigns,?_⟩
  obtain ⟨hprior,hnoise⟩ := World.sees_sup.mp hy
  obtain ⟨hr,hs⟩ := World.sees_prod.mp hprior
  refine World.sees_finset_sup.mpr ⟨hs.assigns,fun x _ => ?_⟩
  refine World.sees_tap.mpr ⟨hs.assigns,?_⟩
  have h₁ := (World.sees_tap.mp (hr.mono (hx x))).2
  have h₂ := (World.sees_tap.mp hnoise).2.cool (b := up (t x))
    (fun _ => by rw [temp_up,temp_up];exact ht x)
  have h₃ := h₂.map₂ h₁
    (fun _ m r => (residueMap x.2.val (p : 𝓞 E))⁻¹ * (residueMap x.2.val m - r))
  simp only [plus213,map_add,map_mul,add_sub_cancel_left] at h₃
  have he (r : rf186 x.2.val) : (residueMap x.2.val (p : 𝓞 E))⁻¹ *
      (residueMap x.2.val (p : 𝓞 E) * r) = r := inv_mul_cancel_left₀ (hp x) r
  simp only [he] at h₃
  simp only [hz] at h₃
  exact h₃

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue1674
