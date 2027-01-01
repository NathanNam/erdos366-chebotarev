import SK1517Sort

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


open Erdos366.RegisterGate Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width)
open Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
open Real
set_option maxHeartbeats 2800000

omit [IsGalois ℚ E] [Fintype L] in
theorem inject1517 (G : ℕ) (s : ℝ) (hs : 0 < s) :
    Function.Injective (entry1502 (L := L) (E := E) G s hs) := by
  rintro ⟨l,g,I⟩ ⟨l',g',K⟩ h
  have hl : l = l' := congrArg Entry.leaf h
  have hg : g = g' := congrArg Entry.aut h
  have ha : s * I.lo = s * K.lo := congrArg Entry.lo h
  have hb : s * I.hi = s * K.hi := congrArg Entry.hi h
  have hI := Band.ext (mul_left_cancel₀ hs.ne' ha) (mul_left_cancel₀ hs.ne' hb)
  rw [hl,hg,hI]

omit [IsGalois ℚ E] [Fintype L] in
theorem ends1517 (G : ℕ) (θ : ℝ) (l : L) (g : Gal(E/ℚ)) (I : Band) :
    let a := entry1502 G (exp θ) (exp_pos _) (l,g,I)
    left a = θ + log I.lo ∧ 0 < width a ∧ left a + width a = θ + log I.hi := by
  intro a
  have hi := I.pos.trans I.lt
  have hl : left a = θ + log I.lo := by
    change log (exp θ * I.lo) = _
    rw [log_mul (exp_pos _).ne' I.pos.ne',log_exp]
  have hw : width a = log I.hi - log I.lo := by
    change log (exp θ * I.hi / (exp θ * I.lo)) = _
    rw [mul_div_mul_left _ _ (exp_pos _).ne',log_div hi.ne' I.pos.ne']
  rw [hl,hw]
  exact ⟨rfl,sub_pos.mpr (log_lt_log I.pos I.lt),by ring⟩

omit [IsGalois ℚ E] [Fintype L] in
theorem split1517 (G : ℕ) (θ C : ℝ) (J : List (Pair L E))
    (nd : J.Nodup) (all : ∀ i, i ∈ J) (U : Labels E L)
    (bounds : ∀ l g I, (l,g,I) ∈ U → 0 < θ + log I.lo ∧ θ + log I.hi ≤ C)
    (gap : ∀ l g I K, (l,g,I) ∈ U → (l,g,K) ∈ U → I ≠ K → I.hi < K.lo ∨ K.hi < I.lo) :
    ∃ P : Pair L E → List (Entry L E),
      (J.flatMap P).Perm (list1502 G (exp θ) (exp_pos _) U) ∧
      (∀ i, Pattern left width C (P i)) ∧
      (∀ i, ∀ r ∈ P i, (r.leaf,r.aut) = i) ∧
      (∀ i, U = ∅ → P i = []) := by
  let f := entry1502 (L := L) (E := E) G (exp θ) (exp_pos _)
  let R := U.toList.map f
  have hn : R.Nodup := U.nodup_toList.map (inject1517 G _ _)
  obtain ⟨P,perm,mem,h⟩ := partition1517 (fun a : Entry L E => (a.leaf,a.aut)) left J nd all R hn
  have origin (l : L) (g : Gal(E/ℚ)) (r : Entry L E) (hr : r ∈ P (l,g)) :
      ∃ I : Band, (l,g,I) ∈ U ∧ r = f (l,g,I) := by
    obtain ⟨hm,he⟩ := (mem _ _).mp hr
    obtain ⟨⟨l',g',I⟩,hi,rfl⟩ := List.mem_map.mp hm
    change (l',g') = (l,g) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨I,Finset.mem_toList.mp hi,rfl⟩
  refine ⟨P,perm,?_,fun i r hr => ((mem i r).mp hr).2,?_⟩
  · rintro ⟨l,g⟩
    have safe (r : Entry L E) (hr : r ∈ P (l,g)) :
        0 < left r ∧ 0 < width r ∧ left r + width r ≤ C := by
      obtain ⟨I,hI,rfl⟩ := origin l g r hr
      obtain ⟨lo,pos,hi⟩ := ends1517 G θ l g I
      exact ⟨(bounds _ _ _ hI).1.trans_eq lo.symm,pos,hi.trans_le (bounds _ _ _ hI).2⟩
    refine ⟨apart1517 _ _ _ _ (fun r hr => (safe r hr).1.le) (h _).1 (h _).2 ?_,safe⟩
    intro a ha b hb neq ord
    obtain ⟨I,hI,rfl⟩ := origin l g a ha
    obtain ⟨K,hK,rfl⟩ := origin l g b hb
    have n : I ≠ K := by intro eq; subst K; exact neq rfl
    obtain ⟨li,wi,ui⟩ := ends1517 G θ l g I
    obtain ⟨lk,wk,uk⟩ := ends1517 G θ l g K
    rcases gap l g I K hI hK n with lt|lt
    · exact ui.trans_le ((add_le_add (le_refl θ) (log_lt_log (I.pos.trans I.lt) lt).le).trans_eq lk.symm)
    · have bad : left (f (l,g,K)) + width (f (l,g,K)) < left (f (l,g,I)) :=
        uk.trans_lt ((add_lt_add_of_le_of_lt (le_refl θ) (log_lt_log (K.pos.trans K.lt) lt)).trans_eq li.symm)
      exact False.elim (bad.not_ge (ord.trans (le_add_of_nonneg_right wk.le)))
  · intro i hU
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have hr' := ((mem i r).mp hr).1
    simp [R,hU] at hr'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inject1517
#print axioms Erdos366.Skeleton.Neutral.ends1517
#print axioms Erdos366.Skeleton.Neutral.split1517
