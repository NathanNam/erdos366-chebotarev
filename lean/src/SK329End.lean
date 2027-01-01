import SK329Line
import SK324End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Station
variable {M j k : ℕ} (T : Slots E M) (g h : Aut E)

omit [IsGalois ℚ E] in
theorem distinction329 (hg : T.label g = T.label h) (hne : h ≠ g)
    (hn : 0 < n) (he : Even n) (hj : 0 < j) (hk : 0 < k) {X : ℝ} (hX : 192 ≤ X) :
    ∃ i : Remaining (Supply T n j) (Move E n j) k,
      (∃ t : Fin (2*k), i.2 = some t ∧ t.val < k) ∧
      (fixedBatch T n j).scalar k X i g 2 ≠ (fixedBatch T n j).scalar k X i h 2 := by
  let v : Move E n j := (g,0,⟨j-1,by omega⟩,false)
  let D := (Clock.all E n j).phase g (j-1) false
  let R := D.ask 0 (dyad_bounds (2*n)).2.1 g false
  obtain ⟨a,ha⟩ := hit_two (A:=place T g) (g:=g) ⟨true,center T g⟩
  have hb : a.1 = true := (place T g).side_eq g ha.1 (center T g)
  have hh : (place T g).hit a h 2 := by
    simpa only [Station.hit,Station.side,Station.tag,place_T,hg] using ha
  have hh' := (last329 g hn he hj).2 a hb (view_eq (u:=two) ha)
  have hL : R.L a ≤ n := hh'.1
  have hH : R.H a = 2*n := hh'.2
  have hlg : R.high g = false := by simp only [R,Change.ask];rfl
  have hhh : R.high h = true := by simp only [R,Change.ask,ite_eq_right hne];rfl
  have hne' : (absorb R).y a g ≠ (absorb R).y a h := by
    change R.goal a g ≠ R.goal a h
    simp only [Ask.goal,hlg,hhh,Bool.false_eq_true,ite_false,ite_true]
    omega
  obtain ⟨t,ht,hd⟩ := differ329 g h (place T g) (absorb R) hk hX ha hh hne'
  exact ⟨(.inr v,some t),⟨t,rfl,ht⟩,hd⟩

open Read366
theorem actual329 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (hn : 0 < n) (he : Even n)
    (hj : 0 < j) (hk : 0 < k) {X : ℝ} (hX : 192 ≤ X) :
    ∃ i : Remaining (Supply T n j) (Move E n j) k,
      (∃ t : Fin (2*k), i.2 = some t ∧ t.val < k) ∧
      ¬ LabelProfile T ((fixedBatch T n j).scalar k X i) := by
  obtain ⟨g,h,hh⟩ := noncommute308 hA hz hu
  have heq : T.label (g*h) = T.label (h*g) := cyclic324 T g h
  have hne : h*g ≠ g*h := by
    intro h'
    apply hh
    exact DFunLike.congr_fun h'.symm _
  obtain ⟨i,ht,hi⟩ := distinction329 T _ _ heq hne hn he hj hk hX
  exact ⟨i,ht,fun hp => hi (Nat.cast_injective (R:=ℝ) (hp 2 _ _ heq))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.distinction329
#print axioms Erdos366.Skeleton.Neutral.actual329
