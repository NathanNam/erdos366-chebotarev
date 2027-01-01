import IsolateTally
import IsolateSchedule

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 2600
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
variable (T : Slots K M) (C : Axis T) (n j : ℕ)

def ownerProfile := spec T (rep C)

def used {n j : ℕ} (v : Move K n j) :=
  (action n v.2.2.1 v.1 v.2.2.2).Selected (ownerProfile T C) label n v.2.1

def pair {n j : ℕ} (v : Move K n j) : Pair K :=
  (fun z => (fixedBatch T n j).delivered (.inr v) z.1 z.2.val,
   fun z => (fixedBatch T n j).displaced v z.1 z.2.val)

theorem sameProfile {h : Aut K} (ha : axis T h = C) :
    ownerProfile T C = spec T h := by
  have hm : mask T (rep C) = mask T h := by
    funext g
    simp only [mask,axis_rep,ha]
  rw [ownerProfile,spec,spec,hm]

theorem used_axis {v : Move K n j} (hu : used T C v) : axis T v.1 = C := by
  rcases v with ⟨h,i,t,b⟩
  obtain ⟨⟨g,u⟩,he,hg⟩ := hu
  change g = h at he
  subst g
  change axis T h = C
  by_contra hne
  have hq : ownerProfile T C (h,u) = Interlace.quiet := by
    simp [ownerProfile,spec,profile,mask,axis_rep,hne]
  change (action n t h b).input (ownerProfile T C) n (h,u) i ≠
    (action n t h b).output (ownerProfile T C) n (h,u) i at hg
  simp [Event.input,Event.output,hq,Spec.clip,Spec.ceiling,Spec.bottom,Spec.base,Interlace.quiet] at hg

theorem unused (hj : 0 < j) {v : Move K n j} (ha : axis T v.1 = C)
    (hu : ¬ used T C v) (g : Aut K) (u : Freq) :
    (fixedBatch T n j).delivered (.inr v) g u.val = 0 ∧
    (fixedBatch T n j).displaced v g u.val = 0 := by
  rcases v with ⟨h,i,t,b⟩
  change ¬ (action n t h b).Selected (ownerProfile T C) label n i at hu
  rw [sameProfile T C (h:=h) ha] at hu
  exact padding T n t h b hj i hu g u

theorem item_eq (hj : 0 < j) (v : Move K n j) (hu : used T C v) :
    item n (ownerProfile T C) (action n v.2.2.1 v.1 v.2.2.2) v.2.1 = pair T v := by
  have ha := used_axis T C n j hu
  rcases v with ⟨h,i,t,b⟩
  have hm := sameProfile T C (h:=h) ha
  rw [hm]
  change (action n t h b).Selected (ownerProfile T C) label n i at hu
  rw [hm] at hu
  let a : (action n t h b).Aux (spec T h) label n := ⟨i,hu⟩
  dsimp only [item,pair]
  apply Prod.ext
  · funext z
    rcases z with ⟨g,u⟩
    exact (incoming_match T n t h b hj a g u).symm
  · funext z
    rcases z with ⟨g,u⟩
    change _ = (place T h).requested (((Clock.all K n j).phase h t.val b).ask i (dyad_bounds (2*n)).2.1 h false) g u.val
    refine Eq.trans ?_ (read_action T n t h b hj a false g u).symm
    change (if g = h then (action n t h b).input (spec T h) n (g,u) i else _) = _
    by_cases hg : g = h
    · subst g; rfl
    · rw [ite_eq_right hg,ite_eq_right hg]
end Census

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.sameProfile
#print axioms Census.used_axis
#print axioms Census.unused
#print axioms Census.item_eq
