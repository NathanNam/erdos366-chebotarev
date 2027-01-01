import SK149End
import FlagIntegral

/-! The level bases may use different reindexing equivalences at different
frequencies. Their determinants still agree in absolute value on each cell. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}

open Global366.SlotEnergy.Component

omit [NumberField E] [IsGalois ℚ E] in
theorem stage_level_sign {I V : Type} [Fintype I] [AddCommGroup V] [Module E V]
    {r r' : P → ℕ} {o o' : I → ℕ} (j : ℕ) (a : P → V) {z z' : I → V}
    (A : RowBasis E (atLevel r a j) (atLevel o z j))
    (B : RowBasis E (atLevel r' a j) (atLevel o' z' j))
    (hr : r = r') (ho : o = o') (hz : z = z') :
    A.determinant = B.determinant ∨ A.determinant = - B.determinant := by
  subst r' o' z'
  exact A.determinant_sign B

variable (d : Presentation x y P S L n) (b : Stage d)

theorem stage_det_ne (hp : padded d b) (g : Gal(E/ℚ)) (u : ℝ) :
    g (transformedDet d b g u) ≠ 0 := by
  refine (map_ne_zero_iff g g.injective).mpr (div_ne_zero (d.rows.multDet_ne _ _) ?_)
  exact prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp.1 i).1)

theorem stage_det_on_cell (hD : d.Regular) (g : Gal(E/ℚ))
    (m : Fin d.mesh.N) (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z m.val) (d.mesh.z (m.val+1)))
    (p : Nat.Primes) (v : PPlace E p.val) :
    v.val.abv (g (transformedDet d b g u)) =
      v.val.abv (g (transformedDet d b g (d.mesh.z m.val))) := by
  have hz : 0 < d.mesh.z m.val := d.mesh.positive.trans_le
    (d.mesh.increasing.monotoneOn (Nat.zero_le _) m.isLt.le (Nat.zero_le _))
  have hu' := hz.trans_le hu.1
  have hc (j : P) := (d.step j).on_cell g m.val m.isLt u hu
  have hr := hD g m.val m.isLt u hu
  have ho := orders_steps d.mesh d.rows d.step d.scalarStep g m.val m.isLt u hu
  have he := funext hc
  simp only [← norm_atPlace p v, transformedDet, RowSystem.multDet, map_div₀,
    norm_div, map_prod, norm_prod, hc]
  congr 1
  apply prod_congr rfl
  intro k _
  have hk := Nat.succ_pos k
  have ha := stage_level_sign (k+1) d.rows.packetRows
    (d.rows.basis g u hu' (k+1) hk) (d.rows.basis g (d.mesh.z m.val) hz (k+1) hk) he ho hr
  simp only [RowSystem.levelDet,dite_eq_left hu',dite_eq_left hz,dite_eq_left hk]
  rcases ha with h|h
  · exact congrArg (fun z => ‖atPlace p v (g z)‖) h
  · have eq := congrArg (fun z => ‖atPlace p v (g z)‖) h
    simp only [map_neg,norm_neg] at eq
    exact eq

end
end Erdos366.Skeleton.Neutral
