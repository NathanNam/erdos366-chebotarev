import SK348End
import SK347Rows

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
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Interlace Station LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {M j k b : ℕ}


/-- Cofinal degree and frequency choices with a single realized plan
per choice. The growth parameters precede both choices. -/
def layouts349 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ x y : K, y ≠ 0 →
    ∀ (M : ℕ) (T : Slots K M), 385 ≤ M → NullPairs T →
    ∀ j k : ℕ, 0 < j → ∀ hk : 0 < k,
    ∃ (H : ℝ) (m : ℕ), 1 ≤ H ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Even n ∧
      ∀ R : ℕ, ∃ (X : ℝ) (hX : 192 ≤ X) (f : layout345 (fixedBatch T n j) hk X x y n),
        (R:ℝ) ≤ X ∧ fit348 (make345 (fixedBatch T n j) hk
          (dyad_bounds (2*n)).1 (enough T n j k) hX f) H m (1/2000)

theorem choose349 (hplan : layouts349) (hi : Imaginary E) (T : Slots E M) (hy : y ≠ 0)
    (hf : (Reflection.fixes T).card ≤ b) (hm : 385 ≤ (M:ℝ))
    (h : NullPairs T) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {B : ℝ} (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (w : L → Bits E),
      grid.value (stack w) ≤ B * (Fintype.card L:ℝ)^2)
    (hround : 4*rateWith b (Dsource/6) 5 4/j ≤ 1/2000)
    (hprime : 2*rateWith b (Dsource/6) 5 4*j/M ≤ 1/2000)
    (hstep : 8*((6*((5:ℕ):ℝ))*(B*(2*((4:ℕ):ℝ))^2))*j/k ≤ 1/2000) :
    usable319 x y := by
  obtain ⟨H,m,hH,hl⟩ := hplan E hi x y hy M T (by exact_mod_cast hm) h j k hj hk
  obtain ⟨V,hV,hv⟩ := bounded_bits E
  let C := rateWith b (Dsource/6) 5 4
  let B' := (6*((5:ℕ):ℝ))*(B*(2*((4:ℕ):ℝ))^2)
  let p := 14*k*5*Module.finrank ℚ E*j
  let q : ℕ := 6113*4
  let U := curve p 4 V
  have hd : 0 ≤ Dsource := Dsource_eq.symm ▸ Spectral93.dplus_nonneg
  have hc : 0 ≤ C := by unfold C rateWith Sink.Exterior.charge; positivity
  have hb' : 0 ≤ B' := by unfold B'; positivity
  obtain ⟨n₀,_,hdeg⟩ := cutoff U
  obtain ⟨n₁,hgrowth⟩ := growth_threshold ((p:ℝ)*q) H m ((1/2000)/2)
  obtain ⟨n,hdeg',hn,he,hplan'⟩ := hl (n₀+n₁+j+k)
  have hη : (0:ℝ) < 1/2000 := by norm_num
  have hg := (hgrowth n (by omega)).2
  have hJ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hK : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hM : (0:ℝ) < (M:ℝ) := by linarith
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hbound : Component.stage C B' U j M k n (1/2000) ≤ 0.027165/6 := by
    apply (shrink C B' U j M k n (1/2000) hc hb' hJ hK hM hnj hnk).trans
    change 4*C/j ≤ 1/2000 at hround
    change 2*C*j/M ≤ 1/2000 at hprime
    change 8*B'*j/k ≤ 1/2000 at hstep
    linarith only [hround,hprime,hstep,hdeg n (by omega)]
  choose Y hY F hfit using hplan'
  have htend : Tendsto Y atTop atTop :=
    tendsto_atTop.2 fun a => by
      obtain ⟨b,hb⟩ := exists_nat_gt a
      filter_upwards [eventually_ge_atTop b] with r hr
      exact hb.le.trans ((Nat.cast_le.mpr hr).trans (hfit r).1)
  let W := fixedBatch T n j
  have hr := (dyad_bounds (2*n)).1
  have hP := enough T n j k
  have ht := (tree_linear hn (show 0 < 2 by decide) (le_refl (2*n))).1
  have ha := small T n hj
  have har : Under (fun l => archError (seq345 W hk hr hP hY F l).build.data (target E n))
      (archRate C j M n) (cubic E n) := by
    intro ε hε
    refine Eventually.of_forall fun l => ?_
    have hh := cost346 hn he hj hk hm hf (hY l) (F l)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le)
      (by unfold cubic; positivity))
  obtain ⟨l,_,p',hp,hb'',hsc,_⟩ :=
    present348 W hk hr hP hY F hn (by decide : 1 ≤ 4) ht ha h htend hb hs hV hv
      (fun N => ⟨N,le_rfl,(hfit N).2⟩) har hH hη hg hbound 0
  exact usable347 p' T (by rw [hsc]; exact fun _ => labelOnly343 T W _ _) hn he hp hb''


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layouts349
#print axioms Erdos366.Skeleton.Neutral.choose349
