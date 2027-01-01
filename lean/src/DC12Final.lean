import DC12Threshold
import DC12Placed

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
open Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.RunFactors
open Erdos366.UniformStep (pad grain log_large Separate)
variable {C L : ℝ} {k e : ℕ}
  {P : Pair β E → Fin (k+1) → List (Entry β E)} {J : List (Pair β E)}
  {R : Circles k → ℝ} {m : Circles k → ℕ}

/-- For a fixed pattern size bound choose the common moduli first.
After the periods and actual patterns are supplied, construct phases
and translations on the whole set of levels, uniformly over all
candidate and symbol choices. The old schedule now receives its
tiling input from the constructed array. -/
theorem simultaneous (k e F : ℕ) (he : 0 < e) (hc : 0 ≤ C) :
    ∀ᶠ G : ℕ in atTop,
    ∃ m : Circles k → ℕ, (∀ i, 0 < m i) ∧
      (Pairwise fun i j => Nat.Coprime (m i) (m j)) ∧
      (∀ i, target k G (log G) i ≤ pad G/100*m i ∧
            pad G/100*m i ≤ target k G (log G) i+1) ∧
      ∀ R : Circles k → ℝ, (∀ i, |R i - pad G/100*m i| ≤ grain G) →
      Good G (log G) C e R ∧
      ∀ {β E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
        (J : List (Pair β E)) (P : Pair β E → Fin (k+1) → List (Entry β E)),
        J.Nodup → (∀ i, i ∈ J) → budget J P e k ≤ F →
        (∀ i s, Pattern left width C (P i s)) →
        (∀ i s, ∀ r ∈ P i s, (r.leaf,r.aut) = i) → (∀ i, P i 0 = []) →
        ∃ x t, Placed G J P R e x t := by
  filter_upwards [thresholds k e C,schedule k (1+(F:ℝ))] with G big sched
  obtain ⟨hg,hl,large,box⟩ := big
  obtain ⟨m,mp,mc,band,ready⟩ := sched
  refine ⟨m,mp,mc,band,?_⟩
  intro R near
  have gp : (0:ℝ) < G := by exact_mod_cast hg
  have good : Good G (log G) C e R :=
    good_of_grid (m:=m) hl (exp_log gp) large box band near
  refine ⟨good,?_⟩
  intro β E _ _ _ J P nd all card ok labels empty
  obtain ⟨x,tiled⟩ := tiled_grid good hc nd all ok labels empty he
  obtain ⟨t,positions,close,_⟩ := ready R near _ (size_real hg card) x tiled.1
  refine ⟨x,t,tiled,positions,?_⟩
  intro a j s h hh p eq hp sp v
  have join := (tiled.2 a j s).2 h hh
  have bound := (good.2.2.1 s).2
  dsimp only at join
  rw [eq] at join bound
  exact close eq hp sp v bound join

end
end Erdos366.GroupOrder
