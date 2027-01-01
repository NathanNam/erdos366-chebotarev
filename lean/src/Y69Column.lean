import Y69Correction

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
open Erdos366.Action
variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

variable (C : Coeff u S Y) (D : Coeff u R X) (e : ∀ i, X i →+* Y i)

def col (w : S) : ∀ i, X i →+ Y i :=
  fun i => (C.act w i).comp (e i).toAddMonoidHom

def readCol (Q : BProbe L I Y) (w : S) : BProbe L I X :=
  (C.star w Q).pull (fun i => (e i).toAddMonoidHom)

theorem read_pull (Q : BProbe L I Y) (w : S) :
    readCol C e Q w = Q.pull (col C e w) := BProbe.pull_pull .. 

theorem read_le (P : BProbe L I X) (M Q : BProbe L I Y) (hm : M.Stable)
    (hq : Q ≤ M) (he : M.pull (fun i => (e i).toAddMonoidHom) ≤ P)
    (w : S) : readCol C e Q w ≤ P :=
  (BProbe.pull_mono _ ((C.star_mono w hq).trans (C.star_le hm w))).trans he

def Compatible : Prop :=
  ∀ r : R, ∀ᶠ i in u, C.rep (algebraMap R S r) i = e i (D.rep r i)

variable (h : Compatible C D e)

include h in
theorem read_smul (Q : BProbe L I Y) (w : S) (r : R) :
    readCol C e Q (r • w) = D.star r (readCol C e Q w) := by
  rw [Algebra.smul_def,mul_comm,readCol,C.star_mul,readCol]
  generalize C.star w Q = V
  unfold Coeff.star
  rw [BProbe.pull_pull,BProbe.pull_pull]
  apply BProbe.pull_congr
  filter_upwards [h r] with i hi a
  change C.rep (algebraMap R S r) i * e i a = e i (D.rep r i * a)
  rw [hi,map_mul]

def columns (_h : Compatible C D e) (Q : BProbe L I Y) : Submodule R S where
  carrier := {w | readCol C e Q w = ⊥}
  zero_mem' := by
    change readCol C e Q 0 = ⊥
    rw [readCol,C.star_zero,BProbe.pull_bot]
  add_mem' := by
    intro a b ha hb
    change readCol C e Q a = ⊥ at ha
    change readCol C e Q b = ⊥ at hb
    change readCol C e Q (a+b) = ⊥
    apply le_bot_iff.mp
    refine (BProbe.pull_mono _ (C.star_add a b Q)).trans ?_
    rw [BProbe.pull_sup]
    exact sup_le ha.le hb.le
  smul_mem' := by
    intro r a ha
    change readCol C e Q a = ⊥ at ha
    change readCol C e Q (r • a) = ⊥
    rw [read_smul C D e _h,ha,D.star_bot]

theorem mem_columns (Q : BProbe L I Y) (w : S) :
    w ∈ columns C D e h Q ↔ readCol C e Q w = ⊥ := Iff.rfl

theorem col_anti : Antitone (columns (L := L) (I := I) C D e h) := by
  intro U V huv w hw
  rw [mem_columns,readCol] at hw ⊢
  exact le_bot_iff.mp ((BProbe.pull_mono _ (C.star_mono w huv)).trans_eq hw)

theorem of_ann (Q : BProbe L I Y) {w : S} (hw : w ∈ ann C Q) :
    w ∈ columns C D e h Q := by
  rw [mem_ann] at hw
  rw [mem_columns,readCol,hw,BProbe.pull_bot]

end
end Erdos366.Cyclic
