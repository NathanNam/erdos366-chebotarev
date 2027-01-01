import SK611End
import SK585End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X I : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X}
  [Fintype I] [Fintype X] [Nonempty X]
  (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
open scoped ComplexConjugate
open WindowPrice

open Erdos366.PacketCosts WindowPrice.Pool Mean
set_option maxHeartbeats 5600000

theorem arbitrary620 (o : I) (p : InfinitePlace K → Fin 2 → Equiv.Perm I) (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hw : Z.WindowProtocol) (sys : WindowPrice.System K)
    (hrep : Represents sys (Z.coldLab v₀)) (hwarm : sys.W = (realFrame Z v₀).W)
    (B : Test K A) (W : Fin 2 × I → Win K A) (β : Fin 2 × I → Band) (H : Fin 2 × I → ℝ)
    (hp : ∀ v s, (W (turn580 (p v) (partner536 s))).cut.I ≤ (W (turn580 (p v) s)).cut.J)
    (hwt : ∀ v s, (W (turn580 (p v) s)).cut.I.mass / (β (turn580 (p v) s)).lo =
      (W s).cut.I.mass / (β s).lo)
    (hd : ∀ s, (W s).d = 1)
    (hc : ∀ (φ : K →+* ℂ) k x, φ ((W (1,p (InfinitePlace.mk φ) 1 k)).x x : K) = conj (φ ((W (0,p (InfinitePlace.mk φ) 0 k)).x x : K)))
    (hr : ∀ i, Sensor.ratio (β i) = Sensor.ratio (β (0,o)))
    (hpw : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ i, (W (i,k)).cut.I.mass / (β (i,k)).lo =
      c * ((W (i,o)).cut.I.mass / (β (i,o)).lo))
    (y : I → ℝ) (hy : ∀ k, 1 ≤ y k)
    (hfix : ∀ v i k, y (p v i k) = y k)
    (hroom : ∀ k, 1 - Sensor.ratio (β (0,o)) ≤ 3 * Sensor.ratio (β (0,o)) * y k)
    (hcap : ∀ i, (∑ k, (W (i,k)).cut.I.mass / (β (i,k)).lo *
      ((𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((W (i,k)).x x : K)‖^2+1)) / (y k)^2)) ≤
      (∑ k, (W (i,k)).cut.I.mass / (β (i,k)).lo))
    (ht : B.Taps) :
    let T := B + ∑ i, Test.win (W i) (β i) (H i)
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      κ * (∑ k, goal509 True
        ((W (0,k)).cut.I.mass / (β (0,k)).lo) ((W (1,k)).cut.I.mass / (β (1,k)).lo)
        (Sensor.ratio (β (0,o))) (y k)) := by
  induction he : (fuel B) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : B.Literal
    · obtain ⟨t,h⟩ := match496 B W β H ht hl
      exact paid611 (Mux.solo t W β H) d o p Z v₀ V hk hp hwt hd hc hr hpw y hy hfix hroom hcap hw sys hrep hwarm _ h
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, c, hm, hbad⟩ := hl
    obtain ⟨t,heq⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add,add_comm] at heq
    change Test K A at t
    change B = t + Test.tap a c at heq
    subst B
    have ht' : t.Taps := ((Test.all_add ..).mp ht).1
    dsimp only
    rw [add_right_comm t]
    by_cases ha : a.m = 0
    · refine limit512 sys V hk _ a c ha ?_
      intro m
      have hh : fuel (t + Test.tap {a with m:=m+1} c) < n := by
        simp [← he,Test.tap,fuel_run,weight,ha]
      have htp : Test.Taps (t + Test.tap {a with m:=m+1} c) :=
        (Test.all_add ..).mpr ⟨ht',by simp⟩
      have key := ih _ hh (t + Test.tap {a with m:=m+1} c) W hp hwt hd hc hpw hcap htp rfl
      dsimp only at key ⊢
      rw [add_right_comm t] at key
      exact key
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J',T,s,hi,hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha,e⟩)
      let _ : Fintype (ModO K a.m) := Fintype.ofFinite _
      let M : Env (ModO K a.m) := Env.atom T (ModO K a.m)
      let W' := fun i => (W i).pull (Env.local_fst (B:=M))
      let B' : Test K (A.prod M) := t.pull Env.local_fst + Test.tap (grow a s hi) c
      have hh : fuel B' < n := by
        simpa [B',← he,Test.tap,fuel_run,weight,fuel_pull,grow] using hg
      have hc' (φ : K →+* ℂ) (k) (x) :
          φ ((W' (1,p (InfinitePlace.mk φ) 1 k)).x x : K) = conj (φ ((W' (0,p (InfinitePlace.mk φ) 0 k)).x x : K)) := hc φ k x.1
      have hcap' (i) : (∑ k, (W' (i,k)).cut.I.mass / (β (i,k)).lo *
          ((𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((W' (i,k)).x x : K)‖^2+1)) / (y k)^2)) ≤
          (∑ k, (W' (i,k)).cut.I.mass / (β (i,k)).lo) := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hcap i)
        exact congrArg (fun r => (W (i,k)).cut.I.mass / (β (i,k)).lo * (r / (y k)^2))
          (moment512 (B:=M) (W (i,k)))
      have htB : B'.Taps := by
        simp only [B',Test.Taps,Test.all_add,Test.all_tap,and_true,all_pull]
        exact ht'
      have key := ih _ hh B' W' hp hwt hd hc' hpw hcap' htB rfl
      rw [← grow512 sys V hk _ a c s hi]
      dsimp only [B'] at key
      rw [add_right_comm (t.pull _)] at key
      simp only [map_add,map_sum,Test.win,Test.pull_run,Cmd.pull]
      exact key


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arbitrary620
