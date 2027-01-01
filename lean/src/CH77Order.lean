import CG77Final
namespace Erdos366.LoadGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.RegisterGate
variable {α : Type} {u : Ultrafilter α} {T : Series u} {P Q : α → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]

/-- Interchanging two consecutive requests also preserves the price of
the rest, since its ports still factor through the original context. -/
theorem adjacent (a b : Request T P) (L : List (Request T P))
    (Γ : Ctx T Q) (j : ∀ i, Q i → P i) :
    sequential (a::b::L) Γ j = sequential (b::a::L) Γ j := by
  let x := fun i => a.port i ∘ j i
  let y := fun i => b.port i ∘ j i
  rw [sequential,sequential,sequential,sequential,← add_assoc,← add_assoc]
  refine congrArg₂ (· + ·) (Γ.inc_swap a.probe b.probe x y) ?_
  by_cases h : L = []
  · subst L
    rfl
  obtain ⟨c,hc⟩ := package_list L h
  rw [hc,hc]
  exact ((Γ.att_swap a.probe b.probe x y).inc c.probe
    (fun i p => c.port i (j i p.1.1))).symm

theorem perm_price {L R : List (Request T P)} (e : L.Perm R)
    (Γ : Ctx T Q) (j : ∀ i, Q i → P i) :
    sequential L Γ j = sequential R Γ j := by
  induction e generalizing Q with
  | nil => rfl
  | cons a _ ih =>
    rw [sequential,sequential]
    exact congrArg (_ + ·) (ih (Γ.att a.probe (fun i => a.port i ∘ j i))
      (fun i => j i ∘ Prod.fst))
  | swap a b L => exact adjacent b a L Γ j
  | trans _ _ ih ik => exact (ih Γ j).trans (ik Γ j)

theorem tail_nonneg (L R : List (Request T P))
    (Γ : Ctx T Q) (j : ∀ i, Q i → P i) :
    sequential L Γ j ≤ sequential (L ++ R) Γ j := by
  induction L generalizing Q with
  | nil =>
    rw [List.nil_append,sequential]
    by_cases h : R = []
    · subst R
      exact le_rfl
    obtain ⟨c,hc⟩ := package_list R h
    rw [hc]
    exact Γ.inc_nonneg _ _
  | cons a L ih =>
    rw [List.cons_append,sequential,sequential]
    exact add_le_add le_rfl (ih (Γ.att a.probe (fun i => a.port i ∘ j i))
      (fun i => j i ∘ Prod.fst))

/-- The same extension pays for every continuation, even if the
continuation and initial requests are interleaved in a single list. -/
def Follow (Γ : Ctx T Q) (j : ∀ i, Q i → P i) (L : List (Request T P))
    {W : α → Type} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
    (Ξ : Ctx T W) (g : ∀ i, W i → Q i) :=
  ∀ R M : List (Request T P), M.Perm (L ++ R) →
    sequential M Γ j = sequential L Γ j + sequential R Ξ (fun i => j i ∘ g i) ∧
    sequential R Γ j ≤ sequential L Γ j + sequential R Ξ (fun i => j i ∘ g i)

theorem follow_of_tail (Γ : Ctx T Q) (j : ∀ i, Q i → P i) (L : List (Request T P))
    {W : α → Type} [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
    (Ξ : Ctx T W) (g : ∀ i, W i → Q i)
    (h : ∀ R, sequential (L ++ R) Γ j =
      sequential L Γ j + sequential R Ξ (fun i => j i ∘ g i)) : Follow Γ j L Ξ g := by
  intro R M pm
  refine ⟨(perm_price pm Γ j).trans (h R),?_⟩
  have eq : (L ++ R).Perm (R ++ L) := List.perm_append_comm
  rw [← h R,perm_price eq Γ j]
  exact tail_nonneg R L Γ j

end
end Erdos366.LoadGate
