import CM11Recover
import CM11Loaded
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.Action
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.FreshGate
variable {β : Type} {d : ℕ} {A : β → Set (Fin d → 𝓞 E)}
    {P : Z.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx Z.series P} {j : ∀ i, P i → ∀ l, ↥(A l)}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

/-- The geometric input for one marker class at the common digit top. -/
def Covered (p₀ : ℕ) (κ t : ℝ) (R : List (Entry β E))
    (c : β → ℝ) (ε : ℝ) (l : β) (g : Gal(E/ℚ)) :=
  let D := pooled (matching R l g t) c ε
  Covers p₀ D ∧ ∀ u ∈ D, u * t ≤ κ * Real.log p₀

/-- Multiple entries may participate in one period. Work in the actual
post-reading context and return the label tap there. -/
theorem residue_tap (sp : Split E p) (hk : 0 ≤ κ)
    (hc : ∀ l, 0 < c l) (h : Loaded Z (incl v) A tag c ε R Γ j)
    (l : β) (g : Gal(E/ℚ)) (k : Fin d) [Fintype ↥(A l)]
    (cv : Covered p κ t R c ε l g)
    (ty : Γ.Typed (tag l) (X := fun _ => ↥(A l)) (fun i w => j i w l))
    (hz : Γ.At (X := fun _ => ↥(A l)) 0 (fun i w => j i w l)) :
    Γ.At (X := fun _ => ZMod p) (fun _ => up t)
      (fun i w => coord sp (over v) g ((j i w l).val k)) := by
  have tx := Internal.World.generic_typed (Γ := Γ) (X := fun _ => ↥(A l))
    (x := fun i w => j i w l) ty
  have fx := Internal.World.generic_at (Γ := Γ) (X := fun _ => ↥(A l))
    (x := fun i w => j i w l) hz
  apply (reflect_tap (Γ := Γ) (G := fun _ => ZMod p)).mp
  refine recover (Z := Z) tx fx sp hk (pooled_ok hc ε _) cv.1 cv.2 g
    (fun y => y.val k) (gather hc cv.1 ?_)
  intro r hr
  obtain ⟨hr',eq,ea,top⟩ := Finset.mem_filter.mp hr
  subst l
  subst g
  exact piece hc h r (List.mem_toFinset.mp hr') top k ty hz

end
end Erdos366.SplitDigits
