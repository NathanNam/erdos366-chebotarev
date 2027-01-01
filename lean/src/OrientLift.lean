import OrientRule
import OrientSlots

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (T : Slots K M)

omit [IsGalois ℚ K] in
theorem Slots.product (σ g : Aut K) :
    T.label (σ*g) ≡ T.label σ * T.label g [MOD M] := by
  have h : IsOfFinOrder T.root :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨M,T.prime.pos,T.orderM.pow_eq_one⟩
  apply Nat.ModEq.of_dvd (dvd_of_eq T.orderM.eq_orderOf)
  apply h.pow_eq_pow_iff_modEq.mp
  rw [← T.act]
  change σ (g T.root) = _
  rw [T.act,map_pow,T.act,pow_mul]

omit [IsGalois ℚ K] in
theorem Slots.lift (hp : p.val ≠ M) (r : ℕ) :
    ∃ σ : Aut K, T.label σ ≡ p.val^r [MOD M] := by
  have hh : 0 < p.val^r % M := by
    apply Nat.pos_of_ne_zero
    intro hh
    have hd := T.prime.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hh)
    exact (T.prime.coprime_iff_not_dvd.mp ((Nat.coprime_primes T.prime p.prop).mpr hp.symm)) hd
  obtain ⟨σ,hσ⟩ := T.onto _ hh (Nat.mod_lt _ T.prime.pos)
  exact ⟨σ,by rw [hσ]; exact Nat.mod_modEq _ _⟩

omit [IsGalois ℚ K] in
theorem Slots.lift_iff {σ g h : Aut K} {k : ℕ} (hσ : T.label σ ≡ k [MOD M]) :
    T.label h ≡ k * T.label g [MOD M] ↔ T.label h = T.label (σ*g) := by
  have e := (T.product σ g).trans (hσ.mul_right (T.label g))
  exact ⟨fun h' => (h'.trans e.symm).eq_of_lt_of_lt (T.lt _) (T.lt _),
    fun hh => hh.symm ▸ e⟩

omit [IsGalois ℚ K] in
theorem Slots.cancel (σ : Aut K) {g h : Aut K} (hh : T.label (σ*g) = T.label (σ*h)) :
    T.label g = T.label h := by
  have e := (T.product σ g).symm.trans ((show T.label (σ*g) ≡ T.label (σ*h) [MOD M]
    by rw [hh]).trans (T.product σ h))
  have hc : M.Coprime (T.label σ) := T.prime.coprime_iff_not_dvd.mpr
    (fun hd => (T.lt σ).not_ge (Nat.le_of_dvd (T.pos σ) hd))
  exact (Nat.ModEq.cancel_left_of_coprime hc e).eq_of_lt_of_lt (T.lt _) (T.lt _)

def Sided (T : Slots K M) (a : Aut K → ℝ) :=
  ∀ g h, T.label g = T.label h → a g = a h

omit [IsGalois ℚ K] in
theorem Slots.wave_sided (d : Pulse M) (X u : ℝ) :
    Sided T (fun g => T.wave d X g u) := by
  intro g h hgh
  simp only [Slots.wave,truncatedAt,Slots.index,hgh]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Slots.product
#print axioms Slots.lift
#print axioms Slots.lift_iff
#print axioms Slots.wave_sided
