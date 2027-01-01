import BM78Pair

namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.CascadeGate
open Erdos366.GateExpansion Erdos366.BinaryGate Erdos366.JointGate
open Erdos366.GateHeat hiding ambient
open Erdos366.FreshGate (ambient)
variable {W : World T} {B C J : Sector} {h z : ℝ} {n : ℕ}
    {F : Type} [Field F] [Finite F]

variable {V : Type} {k : V → Type} [∀ v, Field (k v)] [∀ v, Fintype (k v)]
    {N : V → ℕ}

omit [∀ v, Fintype (k v)] in
theorem product_coeff (v : V) (x y : W.Val (fun _ => RawRows k N)) (i : ℕ) (hi : i < N v) :
    coord W v i (mix W (cross k N ()) x y) =
      ((List.range (i+1)).map (pair W v x y i)).sum := by
  funext m w
  rw [apply_sum]
  exact coefficient_law (K := N) (E := fun v (_ : Unit) => k v) v i hi () (x m w) (y m w)

/-- Combine selected child values without assuming their unsupported
coordinates are literally zero. Every diagonal is covered, including
ones in the larger ambient block beyond the current gate width. -/
theorem hot_join [Fintype V] {l : Layout ambient B n} {r : Layout ambient C n}
    (j : J ≤ ambient) (g : Erdos366.Nested.Shares B C J)
    {x y u : W.Val (fun _ => RawRows k N)} {v : V}
    (p : many W l h z v x) (q : many W r h z v y)
    (e : Fragment W ambient J (mix W (cross k N ()) x y) u) :
    many W (.fork J j g l r) h z v u := by
  intro i hi
  have f : Fragment W ambient J (coord W v i (mix W (cross k N ()) x y))
      (coord W v i u) := map_fragment j
        (fun _ => getCoeff N (fun w (_ : Unit) => k w) v i ()) e
  rw [product_coeff v x y i hi] at f
  refine fragment_level j (mask_list_level j _ _ ?_) f
  intro a ha
  have hh := List.mem_range.mp ha
  exact pair_level j g (a := a) (b := i-a) (by omega) (p a (by omega)) (q (i-a) (by omega))

end
end Erdos366.SupplyGate
