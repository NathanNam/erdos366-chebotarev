import BN78Inputs
import BN78Limits

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.BinaryGate Erdos366.DigitMotion 
open Erdos366.FreshGate (ambient)
variable {V β : Type} {F : V → Type} [∀ v, Field (F v)]
    {P : ∀ v, PlaceData (F v)} {n : V → ℕ} {d : β → V → ℕ}
variable [Fintype V] [Fintype β] [∀ v, Fintype (F v)]
    {tag : β → Sector} {s : Tree β Unit} {S : Shape} {J : Sector} {δ B h : ℝ}
open Erdos366.GuardShift
open Erdos366.SupplyGate (slope)

def quotientPrice (T : Series u) (tag : β → Sector) (s : Tree β Unit)
    (A : AlphabetData P d) (q : List (Slot n)) (h : ℝ) :=
  Erdos366.GuardShift.Quote T tag (alphabet F d) ambient (mult P n)
    (fun _ => table A n) s (project P) q h slope Erdos366.SupplyGate.slopes

def fieldPrice (T : Series u) (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (tag : β → Sector) (d : β → V → ℕ) (s : Tree β Unit) (q : List (Slot n)) (h : ℝ) :=
  request T tag ambient s (alphabet F d) (fun _ => encode F d n) q h slope
    Erdos366.SupplyGate.slopes

theorem curves {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (a : Aligned S δ J n tag d s) (A : AlphabetData P d) (q : List (Slot n)) (h : ℝ) :
    Curve (quotientPrice T tag s A q h) ∧ Curve (fieldPrice T F tag d s q h) :=
  ⟨quote_curve T (alphabet F d) a.2.1 a.2.2.1 hc (mult P n) (fun _ => table A n)
      (project P) q h Erdos366.SupplyGate.slopes,
   quote_curve T (alphabet F d) a.2.1 a.2.2.1 hc (cross F n) (fun _ => encode F d n)
      (pick F n) q h Erdos366.SupplyGate.slopes⟩

/-- Agreement at any pair z, 2z above the explicit cutoff. All slot
and carry inputs are proved here for the two encoded products. -/
theorem agreement (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (hn : ∀ v, 0 < n v) (hb : 1 ≤ B) (top : ∀ v, (n v:ℝ) ≤ B)
    (tiny : allowance (levels S) δ ≤ reserve (levels S) B / 2) (hh : 0 ≤ h)
    (A : AlphabetData P d) (q : List (Slot n)) {z : ℝ} (hz : cutoff (levels S) B h ≤ z) :
    Erdos366.GuardShift.Matches (quotientPrice T tag s A q h) (fieldPrice T F tag d s q h) z := by
  obtain ⟨zp,ep,eh⟩ := cut_bounds hb hh tiny
  have len (i : Slot n) (b : β) : (d b i.1 : ℝ) =
      share (fun l => d l i.1) (n i.1) b * (n i.1:ℝ) := by
    have p : (0:ℝ) < n i.1 := by exact_mod_cast hn i.1
    exact (div_mul_cancel₀ _ p.ne').symm
  exact matches_of_maps (κ := Slot n) (R := fun i _ => Cut (P i.1) (i.2.val+1))
    (F := fun i _ => F i.1) (k := fun i => i.2.val)
    (K := fun i => n i.1) (D := fun _ => B) (ε := fun _ => allowance (levels S) δ)
    (ρ := fun _ => reserve (levels S) B) (c := fun i => share (fun b => d b i.1) (n i.1))
    (v := fun i => i.1) (code := alphabet F d) (code' := alphabet F d)
    (m := mult P n) (m' := cross F n) (φ := fun _ => table A n) (φ' := fun _ => encode F d n)
    (π := project P) (ψ := coeff F n) (h := h)
    (t := fun i _ => uniform (P i.1) i.2.val) (q := fun i _ => residue (P i.1) i.2.val)
    (f := lifts A)
    T hc (zp.trans hz) a.2.2.1 a.2.1 q (fun _ => ep)
    (fun _ => eh.trans (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ep)))
    (carry_limits a hd ht r hn hb top tiny) (fun _ => input_size a top) len
    (lift_independent A) (fun i _ => sur _ _) (fun i _ => principal _ _)
    (fun i _ => last_power _ _) (fun i _ => vanishes _ _) (maps_agree P)
    (leaf_equation A) (field_equation A)

end
end Erdos366.AgreeGate
