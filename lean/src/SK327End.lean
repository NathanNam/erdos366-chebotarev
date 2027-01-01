import SK327Family
import SK326End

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

theorem choose327 (T : Slots E M) (hy : y ≠ 0)
    (hf : (Reflection.fixes T).card ≤ b) (hm : 385 ≤ (M:ℝ))
    (h : NullPairs T) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {B : ℝ} (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (w : L → Bits E),
      grid.value (stack w) ≤ B * (Fintype.card L:ℝ)^2)
    (hround : 4*rateWith b (Dsource/6) 5 4/j ≤ 1/2000)
    (hprime : 2*rateWith b (Dsource/6) 5 4*j/M ≤ 1/2000)
    (hstep : 8*((6*((5:ℕ):ℝ))*(B*(2*((4:ℕ):ℝ))^2))*j/k ≤ 1/2000) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ actual327 x y T j k n := by
  obtain ⟨H,hH,hl⟩ := family327 (x:=x) T hy hj hk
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
  obtain ⟨n₁,hgrowth⟩ := growth_threshold ((p:ℝ)*q) H 1 ((1/2000)/2)
  let n := 2*(n₀+n₁+j+k)
  have hn : 0 < n := by unfold n; omega
  have he : Even n := even_two_mul _
  have hη : (0:ℝ) < 1/2000 := by norm_num
  have hg := (hgrowth n (by unfold n; omega)).2
  have hJ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hK : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hM : (0:ℝ) < (M:ℝ) := by linarith
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by unfold n; omega)
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
  have hbound : Component.stage C B' U j M k n (1/2000) ≤ 0.027165/6 := by
    apply (shrink C B' U j M k n (1/2000) hc hb' hJ hK hM hnj hnk).trans
    change 4*C/j ≤ 1/2000 at hround
    change 2*C*j/M ≤ 1/2000 at hprime
    change 8*B'*j/k ≤ 1/2000 at hstep
    linarith only [hround,hprime,hstep,hdeg n (by unfold n; omega)]
  obtain ⟨Y,hk',hY,F,htend,hap⟩ := hl n he hn
  let W := fixedBatch T n j
  have hr := (dyad_bounds (2*n)).1
  have hP := enough T n j k
  have ht := (tree_linear hn (show 0 < 2 by decide) (le_refl (2*n))).1
  have ha := small T n hj
  have hu := legal T (Clock.all E n j) (dyad_bounds (2*n)).2.1 j
  have har : Under (fun l => archError (W.sequence hk' hr hP hY F l).build.data (target E n))
      (archRate C j M n) (cubic E n) := by
    intro ε hε
    refine Eventually.of_forall fun l => ?_
    have hh := W.from_grid hk' hr hP (hY l) (F l) hu hm hf
      ht hn ha (show 0 ≤ Dsource/6 by positivity) (cost_bound T he hn hj)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le)
      (by unfold cubic; positivity))
  obtain ⟨l,_,p',hp,hb'',hsc,_⟩ :=
    present326 W hk' hr hP hY F hn (by decide : 1 ≤ 4) ht ha h htend hb hs hV hv hap
      har he hH hη hg hbound 0
  exact ⟨n,hn,he,Y l,hY l,p',hp,hb'',hsc⟩

/-- Carry the actual scalar profile witness through the three
outer parameter choices in the construction. -/
theorem concrete327 (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (hi : Imaginary F) (x y : F) (hy : y ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : Algebra F K) (_ : IsScalarTower ℚ F K),
      Imaginary K ∧ ∃ (M : ℕ) (T : Slots K M) (j k n : ℕ), 0 < j ∧ 0 < k ∧
        0 < n ∧ Even n ∧ actual327 (incl F K x) (incl F K y) T j k n := by
  have hd : 0 ≤ Dsource := Dsource_eq.symm ▸ Spectral93.dplus_nonneg
  let C := rateWith (Module.finrank ℚ F) (Dsource/6) 5 4
  have hc : 0 ≤ C := by unfold C rateWith Sink.Exterior.charge; positivity
  obtain ⟨j,hj,hround⟩ := cutoff (4*C)
  obtain ⟨m₀,_,hprime⟩ := cutoff (2*C*j)
  obtain ⟨M,hM,hp⟩ := Nat.exists_infinite_primes (max 385 m₀)
  obtain ⟨hm,hM'⟩ := max_le_iff.mp hM
  obtain ⟨K,fK,nK,gK,aK,iK,hi',T,hT⟩ := packetField F hi M hp hm
  let : NeZero M := ⟨hp.ne_zero⟩
  have side := Reflection.from_table T (table_pairs hp (by omega))
  have hnull := (Reflection.null_iff_side T).mpr side
  obtain ⟨b,hb,hstack⟩ := stack_bound K
  let B : ℝ := (6*((5:ℕ):ℝ))*(b*(2*((4:ℕ):ℝ))^2)
  obtain ⟨k,hk,hstep⟩ := cutoff (8*B*j)
  obtain ⟨n,hn,he,h⟩ := choose327 (x:=incl F K x) (y:=incl F K y) T ((map_ne_zero _).mpr hy)
    hT (by exact_mod_cast hm) hnull hj hk hb hstack
    (hround j le_rfl) (hprime M hM') (hstep k le_rfl)
  exact ⟨K,fK,nK,gK,aK,iK,hi',M,T,j,k,n,hj,hk,hn,he,h⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.choose327
#print axioms Erdos366.Skeleton.Neutral.concrete327
