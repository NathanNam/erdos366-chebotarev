import CN11Earlier
import CN11List
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype β] [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

open Erdos366.ReadingGate
open OAI.NumberTheory.Transcendence.Tensor

/-- Original window requests, routed through the first projection.
A single entry contributes one request for each batch coordinate. -/
def original (Z : ScaledModel v κ) {P : Z.ι → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx Z.series P}
    (m : β → Multiplier E) (old : K → LeafData E G tag Γ)
    (c : β → ℝ) (ε : ℝ) (a : K) (z : Entry β E × Fin (batch G)) :
    Request Z.series (fun i => P i × Box K (batch G) (fun l => Residue (m l))) :=
  along (fun _ => Prod.fst) (along (old a).f
    (ticket (I := fun y : Entry β E × Fin (batch G) => tag y.1.leaf)
      (windowAt Z tag c ε) (readRaw Z (incl v) (old a).L) z))

def menu (Z : ScaledModel v κ) {P : Z.ι → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx Z.series P}
    (m : β → Multiplier E) (old : K → LeafData E G tag Γ)
    (R₀ : K → List (Entry β E)) (R : List (Entry β E))
    (c : β → ℝ) (ε : ℝ) (order : List K) :=
  order.flatMap fun a => (expand (batch G) (R₀ a)).map fun z =>
    (original Z m old c ε a z, fee p G R tag ε z.1)

variable (m : β → Multiplier E) (old : K → LeafData E G tag Γ)
    (R₀ : K → List (Entry β E)) (order : List K)

omit [Fintype K] in
theorem requests_eq :
    (menu Z m old R₀ R c ε order).map Prod.fst =
      (schedule Z old c ε R₀ [] order).map (along (fun _ => Prod.fst)) := by
  induction order with
  | nil => rfl
  | cons a q ih =>
    unfold menu schedule at *
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,ih]
    congr 1
    simp only [List.append_nil,requests,List.map_map]
    rfl

end
end Erdos366.RestoreGate
