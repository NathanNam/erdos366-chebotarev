import CN11Menu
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

def charge (q G : ℕ) (tag : β → Sector) (ε : ℝ)
    (R₀ : K → List (Entry β E)) (R : List (Entry β E)) (order : List K) :=
  (batch G:ℝ) * (order.map fun a => ((R₀ a).map (fee q G R tag ε)).sum).sum

omit [Fintype β] in
theorem expand_cost (d : ℕ) (f : Entry β E → ℝ) (l : List (Entry β E)) :
    ((expand d l).map (fun z => f z.1)).sum = (d:ℝ) * (l.map f).sum := by
  induction l with
  | nil => simp [RegisterGate.expand]
  | cons r l h =>
    unfold RegisterGate.expand at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,h,List.map_cons,List.sum_cons,
      mul_add,List.map_map]
    congr 1
    change ((List.finRange d).map (fun _ => f r)).sum = _
    rw [List.map_const',List.sum_replicate,List.length_finRange,nsmul_eq_mul]

omit [Fintype K] in
theorem total (m : β → Multiplier E) (old : K → LeafData E G tag Γ)
    (R₀ : K → List (Entry β E)) (order : List K) :
    ((menu Z m old R₀ R c ε order).map Prod.snd).sum =
      charge p G tag ε R₀ R order := by
  induction order with
  | nil => simp [menu,charge]
  | cons a q h =>
    unfold menu charge at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,h,List.map_cons,List.sum_cons,
      mul_add,List.map_map]
    exact congrArg (· + _) (expand_cost (batch G) (fee p G R tag ε) (R₀ a))

omit [Fintype K] [Fintype β] in
theorem charge_zero (q G : ℕ) (tag : β → Sector) (ε : ℝ)
    (R₀ : K → List (Entry β E)) (R : List (Entry β E)) (order : List K)
    (disjoint : ∀ a ∈ order, ∀ r ∈ R₀ a, r.aut ∉ used R r.leaf) :
    charge q G tag ε R₀ R order = 0 := by
  unfold charge
  suffices (order.map fun a => ((R₀ a).map (fee q G R tag ε)).sum).sum = 0 by rw [this,mul_zero]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
  exact no_overlap G r (disjoint a ha r hr)

end
end Erdos366.RestoreGate
