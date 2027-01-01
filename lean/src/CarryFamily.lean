import CarryThree
import CutoffFamily

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

variable {M : ℕ} {T : Slots K M}
  {x y : K} {p q z n m j k : ℕ} {C B H₀ : ℝ}

/-- The remaining geometric packet task at one degree. All additional
leaves must be actual truncated carries or padding. This predicate imposes
no energy limit or dispersion bound on the inputs. -/
def CarryFamily (T : Slots K M) (x y : K) (C B H₀ : ℝ) (p q z m j k n : ℕ) : Prop :=
  ∃ (P S : Type) (_ : Fintype P) (_ : Fintype S) (r t : ℕ)
    (D : ℕ → Inputs x y P S (Leaves r t) n) (X : ℕ → ℝ)
    (s : P → Bits K) (d : P → Fin (2^t) → Option (Pulse M)),
    0 < r ∧ Fintype.card P ≤ p*n ∧ Fintype.card (Leaves r t) ≤ q*n ∧ copies r ≤ z*n ∧
    Tendsto X atTop atTop ∧ (∀ l, 192 ≤ X l) ∧ (∀ l, (D l).mesh.z 0 = 1) ∧
    (∀ l, (D l).mesh.z (D l).mesh.N = X l) ∧
    (∀ l, (D l).depth = depth r t) ∧
    (∀ l, (D l).marked = marks (fun i => (s i).val) (T.bits d (X l))) ∧
    (∀ N : ℕ, ∃ l ≥ N, Approximable (D l) H₀ m) ∧
    Under (fun l => residue (D l).build.data (Module.finrank ℚ K) (fieldDisc K))
      (residueRate B j k n) (cubic K n) ∧
    Under (fun l => archError (D l).build.data (target K n))
      (archRate C j M n) (cubic K n)

theorem family_of_carries (hn : NullPairs T)
    {W : ℝ} (hw : ∀ s : Bits K, grid.value (bit s.val) ≤ W * Module.finrank ℚ K)
    (hf : CarryFamily T x y C B H₀ p q z m j k n) :
    CutoffFamily x y C B W H₀ p q z m j M k n := by
  obtain ⟨P,S,fp,fs,r,t,D,X,s,d,hrr,hp,hq,hz,hx,hX,h0,h1,hd,hm,ha,hr,hc⟩ := hf
  have hs (l : ℕ) (i : P) : (D l).mesh.Step (bit (s i).val) := by
    have hsize : 0 < copies r := by
      have he := count_eq r
      have h2 : 2^1 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hrr
      omega
    have h := (D l).leafStep i (Sum.inl ⟨0,hsize⟩)
    rw [hm] at h
    exact h
  have hf' (l : ℕ) (i : P) (a : Fin (2^t)) :
      (D l).mesh.Step (indicator (T.bits d (X l)) i a) := by
    have h := (D l).leafStep i (Sum.inr a)
    rw [hm] at h
    exact h
  obtain ⟨hu,hv,hw'⟩ := three_limits hn hx hX h0 h1 d s hf' hs r
  exact ⟨P,S,fp,fs,r,t,D,fun i => (s i).val,fun l => T.bits d (X l),
    fun i => grid.value (bit (s i).val),hp,hq,hz,fun i => hw (s i),hd,hm,hu,hv,hw',
    Eventually.of_forall (fun l => (h0 l).ge),ha,hr,hc⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms family_of_carries
