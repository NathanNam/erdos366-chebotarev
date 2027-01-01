import SK1531End
import SK185Safe
import SK186Estimate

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Real Module
set_option maxHeartbeats 5300000

omit [IsGalois ℚ E] in
theorem margin1550 (N : ℕ) :
    ∀ᶠ G : ℕ in atTop,
      (Fintype.card (Equiv.Perm (Fin N)):ℝ) ≤ exp ((G:ℝ)^4) ∧
      (exp ((G:ℝ)^4)^(N+1))^(finrank ℚ E) < exp ((G:ℝ)^6) := by
  have grow (n : ℕ) (hn : n ≠ 0) : Tendsto (fun G : ℕ => (G:ℝ)^n) atTop atTop :=
    (tendsto_pow_atTop hn).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_exp_atTop.comp (grow 4 (by decide))).eventually
      (eventually_ge_atTop (Fintype.card (Equiv.Perm (Fin N)):ℝ)),
    (grow 2 (by decide)).eventually (eventually_gt_atTop (((N+1:ℕ):ℝ) * (finrank ℚ E:ℝ))),
    eventually_gt_atTop 0] with G h₁ h₂ hg
  refine ⟨h₁,?_⟩
  have h : ((N+1:ℕ):ℝ) * (finrank ℚ E:ℝ) < (G:ℝ)^2 := h₂
  rw [← exp_nat_mul,← exp_nat_mul,exp_lt_exp]
  calc
    _ = ((N+1:ℕ):ℝ) * (finrank ℚ E:ℝ) * (G:ℝ)^4 := by ring
    _ < (G:ℝ)^2 * (G:ℝ)^4 := mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by ring

omit [IsGalois ℚ E] in
theorem unit1550 :
    ∀ᶠ G : ℕ in atTop, ∀ (p : ℕ), p.Prime → (G:ℝ)^6 ≤ log p →
    ∀ (k : ℕ), k ≤ Count d → ∀ B : Matrix (Fin k) (Fin k) (𝓞 E),
      boundedEntries B (exp ((G:ℝ)^4)) → B.det ≠ 0 →
      ∀ (v : PPlace E p) (g : Gal(E/ℚ)), v.val.abv (g (B.det : E)) = 1 := by
  have hall := Filter.eventually_all.mpr (fun i : Fin (Count d+1) => margin1550 (E:=E) i.val)
  filter_upwards [hall] with G h p hp hlog k hk B hB hn
  obtain ⟨hN,hs⟩ := h ⟨k,Nat.lt_succ_of_le hk⟩
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have box : box185 (exp ((G:ℝ)^4)^(k+1)) (B.det:E) := by
    refine ⟨B.det.property,fun σ => ?_⟩
    let ρ := σ.toRingHom.comp (algebraMap (𝓞 E) E)
    have hdet : (Matrix.of fun i j => σ (B i j:E)).det = σ (B.det:E) :=
      (RingHom.map_det ρ B).symm
    rw [← hdet]
    exact detNorm186 hN _ (fun i j => hB i j σ)
  have big : (exp ((G:ℝ)^4)^(k+1))^(finrank ℚ E) < (p:ℝ) :=
    hs.trans_le ((exp_le_exp.mpr hlog).trans_eq (exp_log hp₀))
  exact (safe185 (by positivity) hp big box).resolve_left (fun z => hn (Subtype.ext z))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.margin1550
#print axioms Erdos366.Skeleton.Neutral.unit1550
