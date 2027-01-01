import IsolateRegistry
import IsolateJoinNet

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
set_option maxRecDepth 2600
structure Index (T : Slots K M) (C : Axis T) (A : Net.System K n) (j : ℕ) where
  e : A.S ≃ Chosen T C n j
  table : ∀ s, pair T (e s).val = rows A s

namespace Index
variable {T : Slots K M} {C : Axis T} {A : Net.System K n} (E : Index T C A j)

def col : A.S ↪ Move K n j where
  toFun s := (E.e s).val
  inj' _ _ h := E.e.injective (Subtype.ext h)

def row : Coord n A.S ↪ Supply T n j where
  toFun := Sum.map (fun i => (C,i)) E.col
  inj' := by rintro (i|i) (a|a) <;> simp [E.col.injective.eq_iff]

theorem col_axis (s : A.S) : axis T (E.col s).1 = C :=
  used_axis T C n j (E.e s).property

theorem row_axis (i : Coord n A.S) : clusterOf T (E.row i) = C := by
  cases i with
  | inl i => rfl
  | inr s => exact E.col_axis s

theorem covers {v : Move K n j} (h : used T C v) : v ∈ Set.range E.col := by
  obtain ⟨s,hs⟩ := E.e.surjective ⟨v,h⟩
  exact ⟨s,congrArg Subtype.val hs⟩

variable (hj : 0 < j) (g : Aut K) (u : Freq) (ha : axis T g = C)
include hj ha in
theorem targetSupport :
    Join.Supported E.col (A.dst (g,u)) (fun v => (fixedBatch T n j).displaced v g u.val) := by
  constructor
  · exact fun s => congrFun (congrArg Prod.snd (E.table s)) (g,u)
  · intro v hv
    have hv' := ((active_cluster T n j (b:=1) Nat.zero_lt_one g u.val).2 v hv).trans ha
    apply E.covers
    by_contra h
    exact hv.ne' (unused T C n j hj hv' h g u).2

include hj ha in
theorem sourceSupport :
    Join.Supported E.row (A.incoming (ownerProfile T C) (g,u))
      (fun i => (fixedBatch T n j).delivered i g u.val) := by
  constructor
  · rintro (i|s)
    · change (place T (rep C)).requested (initial K (dyad_bounds (2*n)).2.1) g u.val =
        (ownerProfile T C (g,u)).base n
      rw [read_start,ite_eq_left ha,ownerProfile,spec,profile,ite_eq_left]
      simp [mask,axis_rep,ha]
    · exact congrFun (congrArg Prod.fst (E.table s)) (g,u)
  · intro i hi
    have hi' := ((active_cluster T n j (b:=1) Nat.zero_lt_one g u.val).1 i hi).trans ha
    rcases i with ⟨C',a⟩|v
    · change C' = C at hi'
      subst C'
      exact ⟨.inl a,rfl⟩
    · have hv : used T C v := by
        by_contra h
        exact hi.ne' (unused T C n j hj hi' h g u).1
      obtain ⟨s,hs⟩ := E.covers hv
      exact ⟨.inr s,congrArg Sum.inr hs⟩

end Index
end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Index.col_axis
#print axioms Census.Index.row_axis
#print axioms Census.Index.covers
#print axioms Census.Index.targetSupport
#print axioms Census.Index.sourceSupport
