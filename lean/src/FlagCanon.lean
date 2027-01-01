import FlagForm
import FlagDet

/-! Actual triangularizations with the same packet matrix, priority and
leading matrix have equal determinants in norm, including after integration.
No prior assumption on changes between the two sets of lifts. -/
namespace Global366.SlotEnergy.Component
open GainLink.Packet Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K P S : Type} [Field K] [NumberField K] [Fintype P] [Fintype S]
  {n : ℕ} {x y : K} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  {r t : RowSystem K P S n q f}

theorem lead_of_form (T : Triangular r x y) (g : Aut K) {u : ℝ} (hu : 0 < u)
    {k : ℕ} (hk : 0 < k) :
    Leads (priorities n T.priority)
      (fun i : {i // k ≤ finalOrders f n g u i} => T.priority (block i.val))
      (atLevel (finalOrders f n g u) (r.finalRows g u) k)
      (atLevel (finalOrders f n g u) (monomials S n x y T.c T.d g).row k) := by
  constructor
  · intro i j hj
    exact T.later g u hu i.val (hk.trans_le i.property) j hj
  rintro ⟨i,hi⟩
  funext j
  rw [piece_apply]
  change (if T.priority (block j) = T.priority (block i) then r.finalRows g u i j else 0) =
    monomials S n x y T.c T.d g i j
  simp only [T.unique.eq_iff]
  have hp := hk.trans_le hi
  cases i with
  | inl a =>
    cases j with
    | inl b => exact T.leading g u hu a hp b
    | inr b => simp [block,monomials]
  | inr a =>
    cases j with
    | inl b => simp [block,monomials]
    | inr b =>
      by_cases he : b = a
      · subst b
        simp [monomials,T.scalar g u hu a hp]
      · simp [block,monomials,he,Ne.symm he]

theorem form_earlier (T : Triangular r x y) (U : Triangular t x y)
    (ho : r.packetRows = t.packetRows) (hr : T.priority = U.priority)
    (hc : T.c = U.c) (hd : T.d = U.d) (g : Aut K) (u : ℝ) (hu : 0 < u)
    (k : ℕ) (hk : 0 < k) (i : Coord n S) (hi : k ≤ finalOrders f n g u i) :
    t.finalRows g u i - r.finalRows g u i ∈ span K
      {v | ∃ j, k ≤ finalOrders f n g u j ∧
        priorities n T.priority j < priorities n T.priority i ∧ r.finalRows g u j = v} := by
  have hU := lead_of_form U g hu hk
  rw [← hr,← hc,← hd] at hU
  have hspan : level K (r.finalRows g u) (finalOrders f n g u) k =
      level K (t.finalRows g u) (finalOrders f n g u) k := by
    have e := (r.basis g u hu k hk).span_eq
    rw [ho] at e
    exact e.symm.trans (t.basis g u hu k hk).span_eq
  have hI : LinearIndependent K
      (atLevel (finalOrders f n g u) (monomials S n x y T.c T.d g).row k) :=
    (mono_independent S n T.unimodular g).comp _ Subtype.val_injective
  have hx := lift_difference (lead_of_form T g hu hk) hI hU hspan ⟨i,hi⟩
  apply span_mono _ hx
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j.val,j.property,hj,rfl⟩

theorem form_logdet (T : Triangular r x y) (U : Triangular t x y)
    (ho : r.packetRows = t.packetRows) (hr : T.priority = U.priority)
    (hc : T.c = U.c) (hd : T.d = U.d) :
    r.logdet = t.logdet :=
  flag_logdet r t (priorities n T.priority) ho (form_earlier T U ho hr hc hd)

theorem form_slot (T : Triangular r x y) (U : Triangular t x y)
    (ho : r.packetRows = t.packetRows) (hr : T.priority = U.priority)
    (hc : T.c = U.c) (hd : T.d = U.d) (g : Aut K) (u : ℝ) (hu : 0 < u) :
    r.slotLog g u = t.slotLog g u :=
  flag_slot_log r t (priorities n T.priority) ho (form_earlier T U ho hr hc hd) g u hu

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.lead_of_form
#print axioms Global366.SlotEnergy.Component.form_earlier
#print axioms Global366.SlotEnergy.Component.form_logdet
#print axioms Global366.SlotEnergy.Component.form_slot
