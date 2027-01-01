import FlagSupport

/-! An arbitrary finite flag at a slot. Equality of the graded pieces
gives simultaneous lifts at all orders. No rank equality is assumed. -/
namespace Global366.SlotEnergy.Component
open Submodule Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K I P : Type} [Field K]

theorem recover [Fintype I] (p : I → ℕ) (U W : Submodule K (I → K))
    (hw : W ≤ U) (h : ∀ t, Graded p U t ≤ Graded p W t) : W = U := by
  have step (t : ℕ) : U ⊓ before K p t ≤ W := by
    induction t with
    | zero =>
      intro x hx
      have he : x = 0 := funext fun i => hx.2 i (Nat.zero_le _)
      rw [he]
      exact W.zero_mem
    | succ t ih =>
      intro x hx
      obtain ⟨y,hy,he⟩ := h t (show piece K p t x ∈ Graded p U t from ⟨x,hx,rfl⟩)
      have hz : x-y ∈ U ⊓ before K p t :=
        ⟨U.sub_mem hx.1 (hw hy.1),down (sub_mem hx.2 hy.2) (by rw [map_sub,he,sub_self])⟩
      simpa only [sub_add_cancel] using W.add_mem (ih hz) hy.1
  apply le_antisymm hw
  intro x hx
  refine step (univ.sup p + 1) ⟨hx,?_⟩
  intro i hi
  exact False.elim ((Nat.not_succ_le_self _) (hi.trans (le_sup (f:=p) (mem_univ i))))

def level (K : Type) [Field K] {I P : Type} (old : P → I → K) (q : P → ℕ) (k : ℕ) :=
  span K (Set.range (atLevel q old k))

def Adapted (p : I → ℕ) (old : P → I → K) (q : P → ℕ) (b : I → I → K) (o : I → ℕ) :=
  ∀ k, 0 < k → ∀ t, Graded p (level K old q k) t =
    span K {v | ∃ i, k ≤ o i ∧ p i = t ∧ b i = v}

def lifts (p : I → ℕ) (old : P → I → K) (q : P → ℕ) (b : I → I → K) (o : I → ℕ)
    (i : I) : I → K :=
  Classical.epsilon fun x => x ∈ level K old q (o i) ⊓ before K p (p i+1) ∧
    piece K p (p i) x = b i

variable {p : I → ℕ} {old : P → I → K} {q : P → ℕ} {b : I → I → K} {o : I → ℕ}

theorem lifts_spec (h : Adapted p old q b o) (i : I) (hi : 0 < o i) :
    lifts p old q b o i ∈ level K old q (o i) ⊓ before K p (p i+1) ∧
    piece K p (p i) (lifts p old q b o i) = b i := by
  refine Classical.epsilon_spec (p:=fun x => x ∈ level K old q (o i) ⊓ before K p (p i+1) ∧ piece K p (p i) x = b i) ?_
  have hh : b i ∈ Graded p (level K old q (o i)) (p i) := by
    rw [h _ hi]
    exact subset_span ⟨i,le_rfl,rfl,rfl⟩
  exact hh

theorem leads_level (h : Adapted p old q b o) {k : ℕ} (hk : 0 < k) :
    Leads p (fun i : {i // k ≤ o i} => p i.val)
      (atLevel o (lifts p old q b o) k) (atLevel o b k) :=
  ⟨fun i => (lifts_spec h i.val (hk.trans_le i.property)).1.2,
    fun i => (lifts_spec h i.val (hk.trans_le i.property)).2⟩

theorem lift_flag [Fintype I] (h : Adapted p old q b o) (hi : LinearIndependent K b)
    {k : ℕ} (hk : 0 < k) :
    LinearIndependent K (atLevel o (lifts p old q b o) k) ∧
    level K (lifts p old q b o) o k = level K old q k := by
  refine ⟨independent (leads_level h hk) (hi.comp _ Subtype.val_injective),?_⟩
  apply recover p
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hle : level K old q (o i.val) ≤ level K old q k := by
      apply span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨⟨j.val,i.property.trans j.property⟩,rfl⟩
    exact hle (lifts_spec h i.val (hk.trans_le i.property)).1.1
  intro t
  rw [h _ hk]
  apply span_le.mpr
  rintro _ ⟨i,hio,rfl,rfl⟩
  obtain ⟨⟨_,hs⟩,he⟩ := lifts_spec h i (hk.trans_le hio)
  exact ⟨_,⟨subset_span ⟨⟨i,hio⟩,rfl⟩,hs⟩,he⟩

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.recover
#print axioms Global366.SlotEnergy.Component.lifts_spec
#print axioms Global366.SlotEnergy.Component.lift_flag
