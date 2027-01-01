import SK225Equal
import SK225Pressure
import SK225Start
import SK222End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] [NumberField E] in
theorem mixed225 {z : Row E} (hz : z ≠ 0) : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  by_contra! h
  apply hz
  funext i
  fin_cases i
  · exact h.1
  exact h.2

/-- Every sufficiently late run of failures has a suffix charged
strictly above the stability limit to ONE fixed conjugate. The
discarded prefix has length independent of the run. -/
theorem run225 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      let ρ := Real.exp δ
      ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ L : ℕ,
      (∀ t ∈ Set.Icc j (j+K+L), ¬ atBand d T D none σ η ρ t) →
      ∃ g : Gal(E/ℚ), ∀ t ∈ Set.Icc (j+K) (j+K+L),
        ρ^t*(2/3 + flagMass T/2 + ε/8) < matching223 x y (g x) (g y) D (ρ^t) ρ := by
  obtain ⟨a,ha,h⟩ := persistence222 d T D σ hn he hT hD hη hε heps
  refine ⟨a,ha,?_⟩
  intro δ hδ ρ
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  obtain ⟨K,hK⟩ := over225 d T D σ hn he hx hT hst hD hr hε
  refine ⟨K,?_⟩
  filter_upwards [h δ hδ,hK,start225 d T D σ hn he hT hD hr hε] with j hp ho hs
  intro L hfail
  let A := line183 (boxes221 d T D σ (ρ^j) ρ) (ρ^j*(-(2:ℝ)/3+ε))
  have gen (t : ℕ) (ht : j ≤ t) (ht' : t ≤ j+K+L) :
      ∃ z : Row E, z ≠ 0 ∧ z ∈ rowBall183 (boxes221 d T D σ (ρ^t) ρ)
        (ρ^t*(-(2:ℝ)/3-ε/2)) ∧ A = E ∙ z := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (hp k (fun r hmem => hfail r ⟨hmem.1,hmem.2.trans ht'⟩)).2
  have hb : lineHeight183 A ≤ (flagMass T/2+2)*ρ^j := hs (gen j le_rfl (by omega))
  have charge (t : ℕ) (ht : t ∈ Set.Icc (j+K) (j+K+L)) :
      ∃ z : Row E, z ≠ 0 ∧ A = E ∙ z ∧ ∃ g : Gal(E/ℚ), z 0 * g y = z 1 * g x ∧
        ρ^t*(2/3 + flagMass T/2 + ε/8) < matching223 x y (g x) (g y) D (ρ^t) ρ := by
    obtain ⟨z,hz,hz',heq⟩ := gen t ((Nat.le_add_right j K).trans ht.1) ht.2
    refine ⟨z,hz,heq,ho t ht.1 z hz hz' ?_⟩
    rw [← lineHeightEq183 hz heq]
    exact hb
  obtain ⟨z,hz,ez,g,hg,_⟩ := charge (j+K) ⟨le_rfl,Nat.le_add_right ..⟩
  refine ⟨g,fun t ht => ?_⟩
  obtain ⟨w,hw,ew,b,hb',hbnd⟩ := charge t ht
  rw [← matchTransfer223 hx (mixed225 hw) b hb' D (ρ^t) ρ,
    equal225 x y hw hz (ew.symm.trans ez),matchTransfer223 hx (mixed225 hz) g hg] at hbnd
  exact hbnd

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixed225
#print axioms Erdos366.Skeleton.Neutral.run225
