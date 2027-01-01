import FitMetric
import FitIdentity
import FitPrimes
import FitScalar
import FitMass
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}


theorem sym_lim (hh : FlagFormula d) (h : UniformMetric d g) :
    Tendsto (fun t : ℕ => symLog d (g t) + (n+1:ℝ) * Real.log t) atTop (𝓝 (gram n)) := by
  obtain ⟨hp,hq⟩ := sym_target d hh
  have lim := tendsto_finsetSum univ fun (i : Fin (n+1)) _ =>
    gs_limit d h none (symCoord i)
      (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0) (by simp)
      (fun c w hw j hj => by simp [hw j hj]) (hp i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, hq] at lim
  exact lim

theorem scalar_lim (h : UniformMetric d g) (s : S) :
    Tendsto (fun t : ℕ => graphGS d (g t) (some s) (scalarCoord s) (fun _ => True) +
      Real.log t) atTop (𝓝 0) := by
  simpa only [scalar_peak, Real.log_one] using
    gs_limit d h (some s) (scalarCoord s) (fun _ => True) trivial
      (fun _ _ _ => trivial) (by rw [scalar_peak]; exact zero_lt_one)

theorem centered_limit [IsGalois ℚ F] (hh : FlagFormula d) (h : UniformMetric d g) (hw : Wdata x y T)
    (he : Even n) :
    Tendsto (fun t => centered d T (g t) t) atTop (𝓝 (targetMetric d T)) := by
  let e : ℝ := Module.finrank ℚ F
  have hnz : e ≠ 0 := ne_of_gt (by exact_mod_cast Module.finrank_pos : 0 < (Module.finrank ℚ F : ℝ))
  let G := fun (t : ℕ) (s : S) => graphGS d (g t) (some s) (scalarCoord s) (fun _ => True)
  have ls : Tendsto (fun t : ℕ => ∑ s, (R (d.scalar s) / e * B (d.scalar s) -
      R (d.scalar s) * (G t s + Real.log t))) atTop
      (𝓝 (∑ s, R (d.scalar s) / e * B (d.scalar s))) := by
    refine tendsto_finsetSum _ fun s _ => ?_
    simpa only [mul_zero,sub_zero] using ((scalar_lim d h s).const_mul (R (d.scalar s))).const_sub
      (R (d.scalar s) / e * B (d.scalar s))
  have l := (((((sym_lim d hh h).const_mul e).const_sub (e*(n+1:ℝ)*(n*Fixed.intervalB))).const_mul
    ((n:ℝ)*Fixed.intervalR)).add ls).add ((flags_limit d hh h hw).const_mul e)
  apply l.congr'
  filter_upwards with t
  have eq : (∑ s, R (d.scalar s) / e * (B (d.scalar s) - e * G t s)) =
      (∑ s, (R (d.scalar s) / e * B (d.scalar s) - R (d.scalar s) * (G t s + Real.log t))) +
        (∑ s, R (d.scalar s)) * Real.log t := by
    rw [Finset.sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    field_simp
    ring
  unfold centered graphMain
  dsimp only
  rw [mass_formula d he]
  dsimp only [G,e] at eq ⊢
  rw [eq]
  ring

end
end Erdos366.GraphFit


#print axioms Erdos366.GraphFit.sym_lim
#print axioms Erdos366.GraphFit.scalar_lim
#print axioms Erdos366.GraphFit.centered_limit
