import SK360Batch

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
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {M j k b : ℕ}

variable {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "F[" n "," j "," h "," X "]" => Batch.Layout (fixedBatch T n j) h X x y n
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "V[" n "," j "," k "]" => U[n,j,k] → U[n,j,k] → ℕ

def height360 (E : Type) [Field E] [NumberField E] (j k : ℕ) :=
  factorHS k (5*Module.finrank ℚ E*j) (Masked.factor E j)

def expands360 {hk : 0 < k} (B : Short T x y n j) (F : F[n,j,hk,X]) : Prop :=
  F.c = B.c ∧ F.d = B.d ∧ F.old = expand k B.old

theorem actual360 (C : Certified T x y n j) (hn : 0 < n) (he : Even n) (hj : 0 < j)
    (hk : 0 < k) (hX : 192 ≤ X) :
    ∀ᶠ l in atTop, ∃ F : F[n,j,hk,X], expands360 T (C.F l) F ∧
      fit348 ((W[n,j]).made (x:=x) (y:=y) (n:=n) hk (dyad_bounds (2*n)).1 (enough T n j k) hX F)
        (height360 E j k) 1 (1/2000) := by
  let W := W[n,j]
  have hl := grade T he hj k
  choose G hG using fun l => hl hk X hX x y (C.F l)
  let D := W.made (x:=x) (y:=y) (n:=n) hk (dyad_bounds (2*n)).1 (enough T n j k) hX (G 0)
  have hp : D.flag.c = (G 0).c ∧ D.flag.d = (G 0).d ∧ D.flag.old = (G 0).old :=
    cast_plan n ((W.sheet hk).count X) (G 0)
  have hc₀ : D.flag.c = (C.F 0).c := hp.1.trans (hG 0).1
  have hd₀ : D.flag.d = (C.F 0).d := hp.2.1.trans (hG 0).2.1
  let R := fun τ => expand k (C.X τ)
  have hg : D.Ideal R := by
    have hq : counts D.marked = (W.sheet hk).sourceOrders X := (W.sheet hk).count X
    intro g m hl a _ τ
    let u : Freq := ⟨D.mesh.z m,D.left_pos m hl⟩
    obtain ⟨ha,ht⟩ := C.units g u (a+1) (Nat.succ_pos a) τ
    have h : Test x y D.flag.c D.flag.d g τ (expand k (C.X τ))
        (fun i => counts D.marked i g u.val) (finalOrders D.scalar n g u.val) (a+1) := by
      rw [hc₀,hd₀,hq]
      exact minor_of_shape (shape T n j k) hk X hX x y (C.F 0).c (C.F 0).d
        (C.F 0).det g u _ (Nat.succ_pos a) τ (C.X τ) ha ht
    exact h (D.pair g u.val u.property (a+1) (Nat.succ_pos a))
  have hlim : ∀ (τ : E →ₐ[ℚ] ℂ) i a, Tendsto (fun l => τ ((G l).old i a)) atTop (𝓝 (R τ i a)) := by
    intro τ i a
    simp_rw [fun l => (hG l).2.2]
    exact entry_limit (F:=fun l => (C.F l).old) (X:=C.X) k C.limit τ i a
  have hb : ∀ τ, Inputs.idealHS2 R τ < (height360 E j k * (n:ℝ)^1)^2 :=
    fun τ => LiftChain.fixed_poly (X:=C.X) T k hn hj τ (C.bound τ)
  have hv := batch360 T W hk (dyad_bounds (2*n)).1 (enough T n j k) hX G R hn he
    (fun l => (hG l).1.trans ((C.same_c l).trans (hG 0).1.symm))
    (fun l => (hG l).2.1.trans ((C.same_d l).trans (hG 0).2.1.symm)) hlim hg hb
  filter_upwards [hv] with l h
  exact ⟨G l,hG l,h⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.height360
#print axioms Erdos366.Skeleton.Neutral.expands360
#print axioms Erdos366.Skeleton.Neutral.actual360
