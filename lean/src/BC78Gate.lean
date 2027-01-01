import BC78Fragment

namespace Erdos366.GateExpansion
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {A D : Type}
def pairs (L : List A) (M : List D) := L.flatMap fun i => M.map fun j => (i,j)

theorem pairs_total {G : Type*} [AddCommGroup G] (f : A × D → G) (L : List A) (M : List D) :
    ((pairs L M).map f).sum = (L.map fun i => (M.map fun j => f (i,j)).sum).sum := by
  induction L with
  | nil => simp [pairs]
  | cons a l ih =>
    rw [show pairs (a::l) M = M.map (fun j => (a,j)) ++ pairs l M from rfl]
    rw [List.map_append,List.sum_append,ih,List.map_map]
    rfl

variable {X Y G : α → Type}
    [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

def applyPair (W : World T) (m : ∀ i, X i →+ Y i →+ G i)
    (a : W.Val X) (b : W.Val Y) : W.Val G := fun i p => m i (a i p) (b i p)

omit [∀ i, Finite (G i)] in
theorem raw_expand (m : ∀ i, X i →+ Y i →+ G i) (L : List A) (M : List D)
    (x : A → W.Val X) (y : D → W.Val Y) :
    applyPair W m (L.map x).sum (M.map y).sum =
      ((pairs L M).map fun ab => applyPair W m (x ab.1) (y ab.2)).sum := by
  rw [pairs_total]
  have h (a : W.Val X) :
      applyPair W m a (M.map y).sum = (M.map fun b => applyPair W m a (y b)).sum := by
    induction M with
    | nil => funext i p; simp [applyPair]
    | cons b M ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,← ih]
      funext i p
      exact map_add (m i (a i p)) _ _
  induction L with
  | nil => funext i p; simp [applyPair]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,← ih]
    dsimp only
    rw [← h (x a)]
    funext i p
    simp only [applyPair,Pi.add_apply,map_add,AddMonoidHom.add_apply]

/-- No availability hypotheses are needed when the chosen fragments are given. -/
theorem gate_expand (j : J ≤ I) (m : ∀ i, X i →+ Y i →+ G i) (L : List A) (M : List D)
    (x : A → W.Val X) (y : D → W.Val Y) (z : W.Val G) (v : A × D → W.Val G)
    (whole : Fragment W I J (applyPair W m (L.map x).sum (M.map y).sum) z)
    (parts : ∀ a ∈ pairs L M, Fragment W I J (applyPair W m (x a.1) (y a.2)) (v a))
    (h : ℝ) : W.At (up h) (z-((pairs L M).map v).sum) := by
  rw [raw_expand] at whole
  exact transfer j whole (fragment_sum j _ _ _ parts) ⟨0,by simp⟩

end
end Erdos366.GateExpansion
