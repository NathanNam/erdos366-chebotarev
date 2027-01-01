import CM11Pool
import CM11Small
import CC77Selection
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

/-- Use the specified place of E itself for the branch of the reading. -/
def incl (v : FinPlace E) : E →+* ℂ_[v.resPrime] :=
  (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding

theorem actual (Z : ScaledModel v κ) (g : Gal(E/ℚ)) (x : 𝓞 E) (i : Z.ι) :
    Z.sec (branchOf (v := v) (incl v) g x) i =
      Z.glob i (RingOfIntegers.mapRingHom g.toRingHom x) :=
  Z.sec_embedding (RingOfIntegers.mapRingHom g.toRingHom x) i

/-- The actual register supplies a profile on the conjugate, including
when an old and a new marker occur at different heights. -/
theorem piece (hc : ∀ l, 0 < c l)
    (h : Loaded Z (incl v) A tag c ε R Γ j)
    (r : Entry β E) (hr : r ∈ R) (ht : t ≤ r.height) (k : Fin d)
    (ty : Γ.Typed (tag r.leaf) (X := fun _ => ↥(A r.leaf))
      (fun i w => j i w r.leaf))
    (hz : Γ.At (X := fun _ => ↥(A r.leaf)) 0 (fun i w => j i w r.leaf)) :
    Z.RealizesProfile (canonical Γ) (.full (tag r.leaf)) (rise 0 t (bandOf c ε r))
      (fun i w => RingOfIntegers.mapRingHom r.aut.toRingHom
        ((j i (Internal.World.generic Γ i w) r.leaf).val k)) := by
  let a := fun x : ↥(A r.leaf) => RingOfIntegers.mapRingHom r.aut.toRingHom (x.val k)
  let x := fun i w => j i w r.leaf
  have tx := Internal.World.generic_typed (Γ := Γ) (X := fun _ => ↥(A r.leaf)) (x := x) ty
  have fx := Internal.World.generic_at (Γ := Γ) (X := fun _ => ↥(A r.leaf)) (x := x) hz
  refine ⟨tx.map (fun _ => a),fx.map (fun _ => a),?_⟩
  have tt : Γ.Typed (tag r.leaf) (X := Z.R)
      (fun i w => readRaw Z (incl v) A (r,k) i (j i w)) := by
    filter_upwards [ty] with i hh
    intro w z e
    exact congrArg (fun b : ↥(A r.leaf) =>
      Z.sec (branchOf (v := v) (incl v) r.aut (b.val k)) i) (hh e)
  have z := (Erdos366.FreshGate.realize («p» := windowAt Z tag c ε (r,k)) tt).mpr (h r hr k)
  rw [Z.view_full]
  refine (z.mono (lower_window Z (tag r.leaf) (hc _) r.pos ht)).congr ?_
  exact Eventually.of_forall fun i => funext fun w => actual Z r.aut _ i

end
end Erdos366.SplitDigits
