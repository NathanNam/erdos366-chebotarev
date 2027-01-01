import BQ78Range

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

variable {b r p N : ℕ} [Fact p.Prime]

def Candidates (E : Type) [Field E] [NumberField E] (p b N : ℕ) (R : ℝ) :=
  0 < N ∧ 0 ≤ R ∧ (2*R)^Fintype.card (E →+* ℂ) < p ∧
    ∃ a : Fin N → Fin b → 𝓞 E, Function.Injective a ∧ ∀ x, energy (a x) ≤ R^2

def MatrixBounds (A p : ℕ) (M : Matrix (Fin b) (Fin b) (𝓞 E)) :=
  (∀ i j, (A : 𝓞 E) ∣ M i j - (1 : Matrix (Fin b) (Fin b) (𝓞 E)) i j) ∧
    ∀ i j (σ : E →+* ℂ), ‖σ (M i j)‖ ≤ (((A*p)/2:ℕ):ℝ) * mass σ

def Supported (A p H : ℕ) := 0 < H ∧ ∃ n : ℕ, H ∣ (A*p)^n

theorem one_leaf (s : Finset (FinPlace E)) (hb : 0 < b) (hr : r ≤ b)
    (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ) (over : AboveAll s p) (split : Split E p)
    (A : ℕ) (hA : 0 < A) (co : Nat.Coprime A p) (R : ℝ) (cand : Candidates E p b N R) :
    ∃ M : Matrix (Fin b) (Fin b) (𝓞 E), MatrixBounds A p M ∧
      ∀ H : ℕ, Supported A p H → Covers s H → ∃ L : Set (Fin b → 𝓞 E),
        Bounds E H p b r N R L ∧
        Function.Bijective (fun x : ↥L =>
          evaluate (actual s hb δ h) (lengths s H p b r) M x.val) := by
  obtain ⟨hN,hR,small,a,inj,inside⟩ := cand
  let _ : NeZero N := ⟨hN.ne'⟩
  let V := ↥(fibre s p)
  let _ : DecidableEq V := fun x y => Classical.propDecidable (x = y)
  let P : V → Ideal (𝓞 E) := fun v => v.val.asIdeal
  have distinct : Function.Injective P :=
    fun _ _ e => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext e)
  have norm (v : V) : Ideal.absNorm (P v) = p := by
    have ep := (Finset.mem_filter.mp v.property).2
    rw [show P v = v.val.asIdeal from rfl,v.val.absNorm_eq,(split v.val ep).2,pow_one,ep]
  obtain ⟨φ,_,sep,chosen⟩ := actual_primes P distinct norm hb hr a inj R hR inside small A hA co
  obtain ⟨_,_,g,M,lift,_,u,right,_,su,_,cost⟩ := chosen
  have degree := split_count s p (Fact.out : p.Prime) over split
  have c : ∀ t : ℝ, targets E p r * Real.exp t ≤ N →
      (∑ y, energy (u y)) / targets E p r ≤ R^2 + Real.exp (-t)*boxCost E b p := by
    intro t ht
    unfold targets at ht ⊢
    rw [← degree] at ht ⊢
    exact (cost t (by rwa [Fintype.card_fin])).2
  refine ⟨M,lift.2,?_⟩
  rintro H ⟨hH,n,div⟩ cover
  obtain ⟨f,_,sf,q⟩ := restore sep degree lift hr u right H n hH div
  let w := letter H f u
  let read := evaluate (actual s hb δ h) (lengths s H p b r) M
  have bij : Function.Bijective (fun z => read (w z)) :=
    full_read s hb hr δ h hH cover over split (index_card V degree H p b r)
      (fun z => M.mulVec (w z)) q.2
  have inj' : Function.Injective w := fun _ _ e => bij.1 (congrArg read e)
  exact ⟨Set.range w,bounded_range degree hH R f u sf su c inj',
    range_bijective (u := w) (f := read) bij⟩

end
end Erdos366.BatchGate
