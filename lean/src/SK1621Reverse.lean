import SK1619End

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


open WindowPrice
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1350000
set_option maxRecDepth 13400
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "J₀" => Fin (Fintype.card (Alphabet d ⊕ Y₀))
variable {D₀ B δ : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)} {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E)}

theorem readBack1621 (pr : Finset Nat.Primes) (l : ℕ)
    (u : Readings E (Alphabet d ⊕ Y₀) G)
    (cert : retained1594 G (scaledMass d) D₀ B δ M q R U T)
    (H : ℝ) (h : Fin N → ℝ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    let e := index1604 d
    (base u pr l + extension u (T.submatrix e.symm id) (levels1606 d e H h)).read Z =
      (base u pr l + extension u (common1616 R U M)
        (Sum.elim (fun i => H-h i) (fun _ : Y₀ => 0))).read Z := by
  intro e
  have row (i : Fin N) :
      (T.submatrix e.symm id) (e (.inl (Fin.rev i))) = common1616 R U M (.inl i) := by
    have hi := cert.2.2.2.2.2.2.1 i
    funext c
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,hi]
    cases c <;> rfl
  apply ge_antisymm <;> apply cover1619
  · rintro (i|b) hv
    · exact ⟨e (.inl (Fin.rev i)), by simp [levels1606], row i⟩
    · exact (hv rfl).elim
  · intro j hv
    obtain ⟨i|b,rfl⟩ := e.surjective j
    · refine ⟨.inl (Fin.rev i), by simp [levels1606], ?_⟩
      simpa only [Fin.rev_rev] using (row (Fin.rev i)).symm
    · exact (hv (by simp [levels1606])).elim

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.readBack1621
