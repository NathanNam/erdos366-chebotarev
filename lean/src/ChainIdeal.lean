import ChainPlan

/-! A complex chain criterion for the previous ideal-matrix hypothesis.
We use the actual reference weights, all embeddings and the fixed packet
pairing of Inputs. One certificate controls all positive cuts at a slot.
Any entries in rows or columns of order zero may be filled separately. -/
namespace Global366.SlotEnergy.Component.Chain
open GainLink.Packet Matrix Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {K S P L : Type} [Field K] [NumberField K] [Fintype S] [Fintype P] [Fintype L]
    {n : ℕ} {x y : K} (D : Inputs x y P S L n)
    (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ) (e : Coord n S ≃ P)

/-- The whole limiting matrix, after inverse monomial substitution
and positive column scaling, with packets enumerated by e. -/
def normalizedRows (g : Aut K) (τ : K →ₐ[ℚ] ℂ) : Matrix (Coord n S) (Coord n S) ℂ :=
  Matrix.of fun i j => (∑ r, X τ (e i) r *
    τ (monomials S n D.flag.d (-y) (-D.flag.c) x g r j)) *
      (Real.exp (D.colPrice g τ j) : ℂ)

def packetOrders (g : Aut K) (u : ℝ) (i : Coord n S) :=
  counts D.marked (e i) g u

variable [LinearOrder (Coord n S)]

/-- Entries outside the support of the first positive cut are irrelevant
to every positive cut. M may be a completion on those entries. -/
theorem normalized_cut {g : Aut K} {u : ℝ} (hu : 0 < u) {τ : K →ₐ[ℚ] ℂ}
    {M : Matrix (Coord n S) (Coord n S) ℂ}
    (he : ∀ i j, 0 < packetOrders D e g u i → 0 < finalOrders D.scalar n g u j →
      M i j = normalizedRows D X e g τ i j)
    (A : Cert M (packetOrders D e g u) (finalOrders D.scalar n g u) (RingHom.id ℂ))
    {k : ℕ} (hk : 0 < k) :
    Built (D.idealCut X g u hu k hk τ) := by
  let b : Active (packetOrders D e g u) k ≃
      Active (fun i => counts D.marked i g u) k := e.subtypeEquiv (fun _ => Iff.rfl)
  let f : D.Active g u k ≃ Active (packetOrders D e g u) k :=
    (D.pair g u hu k hk).trans b.symm
  have hb := A.built_minor k f
  have hf (i : D.Active g u k) : e (f i).val = (D.pair g u hu k hk i).val :=
    congrArg Subtype.val (b.apply_symm_apply (D.pair g u hu k hk i))
  convert hb using 1
  ext i j
  change D.idealCut X g u hu k hk τ i j = M (f i).val j.val
  rw [he _ _ (hk.trans_le (f i).property) (hk.trans_le j.property)]
  simp only [Inputs.idealCut,normalizedRows,Matrix.of_apply,hf]

theorem ideal_of_completions
    (h : ∀ (g : Aut K) (m : ℕ), m < D.mesh.N → ∀ τ : K →ₐ[ℚ] ℂ,
      ∃ M : Matrix (Coord n S) (Coord n S) ℂ,
        (∀ i j, 0 < packetOrders D e g (D.mesh.z m) i →
          0 < finalOrders D.scalar n g (D.mesh.z m) j →
          M i j = normalizedRows D X e g τ i j) ∧
        Nonempty (Cert M (packetOrders D e g (D.mesh.z m))
          (finalOrders D.scalar n g (D.mesh.z m)) (RingHom.id ℂ))) :
    D.Ideal X := by
  intro g m hm k _ τ
  obtain ⟨_,he,⟨A⟩⟩ := h g m hm τ
  exact normalized_cut D X e (D.left_pos m hm) he A (Nat.succ_pos k)

/-- Use the full normalized rows directly if no completion is needed. -/
theorem ideal_of_chains
    (h : ∀ (g : Aut K) (m : ℕ), m < D.mesh.N → ∀ τ : K →ₐ[ℚ] ℂ,
      Nonempty (Cert (normalizedRows D X e g τ) (packetOrders D e g (D.mesh.z m))
        (finalOrders D.scalar n g (D.mesh.z m)) (RingHom.id ℂ))) :
    D.Ideal X :=
  ideal_of_completions D X e fun g m hm τ =>
    ⟨_,fun _ _ _ _ => rfl,h g m hm τ⟩

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms normalized_cut
#print axioms ideal_of_completions
#print axioms ideal_of_chains
