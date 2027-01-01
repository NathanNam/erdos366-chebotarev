import CW11Height

namespace Erdos366.DigitLifts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith
open Erdos366.DigitPrice Erdos366.PacketFamily Erdos366.MarkerFee
open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale Erdos366.SplitDigits
open Erdos366.RestoreGate Erdos366.LinearGate

variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β]
    {G : ℕ} {tag : β → Sector}

/-- One genuine step on the given pair of alphabets, with quantitative
input bounds. No bound on the new alphabet is assumed. -/
def Follows {X Y : Type} {A : Env X} {B : Env Y}
    (ds : K → Erdos366.TwoCuts.Leaves E G tag A)
    (ns : K → Erdos366.TwoCuts.Leaves E G tag B) (V : ℝ) : Prop :=
  ∃ (m : β → Multiplier E) (v : FinPlace E) (ξ ε M : ℝ)
      (R : List (Entry β E)) (c : β → ℝ),
    ImageOf ds m ns ∧ Step v ξ G R c ε M m ∧ Generators m V ∧ log v.resPrime.val ≤ V

theorem follows_of_growth {X Y : Type} {A : Env X} {B : Env Y}
    {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
    {ns : K → Erdos366.TwoCuts.Leaves E G tag B} {m : β → Multiplier E}
    {v : FinPlace E} {ξ ε M ω : ℝ} {R : List (Entry β E)}
    {c : β → ℝ} {n : ℕ} {R₀ : K → List (Entry β E)}
    (img : ImageOf ds m ns) (step : Step v ξ G R c ε M m)
    (gen : Generators m ((G:ℝ)^n)) (grow : Growth n G v.resPrime.val ω tag ε R₀) :
    Follows ds ns ((G:ℝ)^n) :=
  ⟨m,v,ξ,ε,M,R,c,img,step,gen,grow.1⟩

theorem one_more {X Y : Type} {A : Env X} {B : Env Y}
    {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
    {ns : K → Erdos366.TwoCuts.Leaves E G tag B} {V : ℝ}
    (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V) (j : ℕ)
    (step : Follows ds ns V) (old : Envelope ds (2*V*(j+1))) :
    Envelope ns (2*V*((j:ℝ)+1+1)) := by
  obtain ⟨m,v,ξ,ε,M,R,c,img,st,gen,logp⟩ := step
  have h := (propagate img st old gen).1
  apply envelope_mono h
  have two : log 2 ≤ 1 := by
    have hlog := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [hlog]
  have digit : log (fieldCost E * v.resPrime.val) ≤ V+V := by
    have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
    rw [log_mul (lt_of_lt_of_le zero_lt_one (fieldCost_ge E)).ne' hp.ne']
    exact add_le_add fixed logp
  have hpos : 0 ≤ V*(j:ℝ) := mul_nonneg (zero_le_one.trans one) (Nat.cast_nonneg _)
  unfold nextHeight
  rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [one,two]
  · linarith only [one,two,digit,hpos]

theorem reached {V : ℝ} (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    {X : ℕ → Type} {A : ∀ j, Env (X j)}
    (ds : ∀ j, K → Erdos366.TwoCuts.Leaves E G tag (A j)) {J : ℕ}
    (start : Envelope (ds 0) V)
    (successors : ∀ j, j < J → Follows (ds j) (ds (j+1)) V) :
    ∀ j, j ≤ J → Envelope (ds j) (2*V*((j:ℝ)+1)) := by
  intro j h
  induction j with
  | zero =>
    apply envelope_mono start
    rw [Nat.cast_zero]
    linarith
  | succ j ih =>
    rw [Nat.cast_succ]
    exact one_more one fixed j (successors j h) (ih (Nat.le_of_succ_le h))

theorem absorb {g : ℝ} (hg : 4 ≤ g) {n d j : ℕ} (hj : (j:ℝ) ≤ g^d) :
    2*g^n*((j:ℝ)+1) ≤ g^(n+d+1) := by
  have g1 : 1 ≤ g := by linarith
  have wh : 1 ≤ g^d := one_le_pow₀ g1
  have p : 0 ≤ g^n := pow_nonneg (zero_le_one.trans g1) n
  calc
    _ ≤ 2*g^n*(g^d+g^d) := mul_le_mul_of_nonneg_left (add_le_add hj wh) (by positivity)
    _ = g^(n+d)*4 := by rw [pow_add]; ring
    _ ≤ g^(n+d)*g := mul_le_mul_of_nonneg_left hg (pow_nonneg (zero_le_one.trans g1) _)
    _ = _ := (pow_succ g (n+d)).symm

/-- The field-dependent threshold works for any positive power. -/
theorem field_threshold (K : Type) [Field K] [NumberField K] :
    ∀ᶠ G : ℕ in atTop, 4 ≤ (G:ℝ) ∧ ∀ n : ℕ, 0 < n →
      log (fieldCost K) ≤ (G:ℝ)^n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 4 (log (fieldCost K)))
  filter_upwards [eventually_ge_atTop N] with g hg
  have h : max 4 (log (fieldCost K)) ≤ (g:ℝ) := hN.le.trans (by exact_mod_cast hg)
  obtain ⟨lo,hi⟩ := max_le_iff.mp h
  refine ⟨lo,fun n hn => hi.trans ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))

/-- A uniform polynomial height bound at every intermediate stage. The
underlying assignment type and the list of marked leaves can both change.
There is no bound on the number of packets in this result. -/
theorem stages {n d : ℕ} (hg : 4 ≤ (G:ℝ)) (fixed : log (fieldCost E) ≤ (G:ℝ)^n)
    {X : ℕ → Type} {A : ∀ j, Env (X j)}
    (ds : ∀ j, K → Erdos366.TwoCuts.Leaves E G tag (A j)) {J : ℕ}
    (len : (J:ℝ) ≤ (G:ℝ)^d) (start : Envelope (ds 0) ((G:ℝ)^n))
    (successors : ∀ j, j < J → Follows (ds j) (ds (j+1)) ((G:ℝ)^n)) :
    ∀ j, j ≤ J → Envelope (ds j) ((G:ℝ)^(n+d+1)) ∧
      ∀ R : K → List (Entry β E), Heights (ds j) R ((G:ℝ)^(n+d+1)) := by
  intro j hj
  have one : 1 ≤ (G:ℝ)^n := one_le_pow₀ (by linarith)
  have step := reached one fixed ds start successors j hj
  have le : (j:ℝ) ≤ (G:ℝ)^d := le_trans (by exact_mod_cast hj) len
  have h := envelope_mono step (absorb hg le)
  exact ⟨h,all_markers h⟩

end
end Erdos366.DigitLifts
