import SK1500Normal
import SK1495Paired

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


open scoped BigOperators NumberField
open WindowPrice
open Erdos366.SourceCost Erdos366.FixedTaps Erdos366.RingGate
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

abbrev residue1501 (E : Type) [Field E] (pr : Finset Nat.Primes) (l : ℕ) :=
  𝓞 E ⧸ Ideal.span {(modulus pr l : 𝓞 E)}

def support1501 (pr : Finset Nat.Primes) : Set ℕ :=
  {q | ∃ p ∈ pr, p.val = q}

theorem prefixOutput1501 (E : Type) [Field E] [NumberField E] (pr : Finset Nat.Primes) (l : ℕ) :
    Output E (support1501 pr) (residue1501 E pr l) := by
  let : NeZero (modulus pr l) := ⟨(modulusPositive pr l).ne'⟩
  change Output E (support1501 pr) (ModO E (modulus pr l))
  apply output_finite
  intro q hq hd
  rw [ModO.card,modulus] at hd
  have h : q ∣ ∏ p ∈ pr, p.val := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hd)
  clear hd
  induction pr using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact (hq.not_dvd_one h).elim
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp] at h
    rcases hq.dvd_mul.mp h with h|h
    · exact ⟨p,Finset.mem_insert_self _ _,((Nat.prime_dvd_prime_iff_eq hq p.property).mp h).symm⟩
    · obtain ⟨r,hr,he⟩ := ih h
      exact ⟨r,Finset.mem_insert_of_mem hr,he⟩

variable (p : Plan d G) {J : Type} (e : Fin p.A × Alphabet d ≃ Alphabet d × J)
  (pr : Finset Nat.Primes) (l : ℕ) {δ : 𝓞 E}
  (coeff : Fin (batch G) → Extension (batch G) δ →ₗ[𝓞 E] 𝓞 E)

def prefixMap1501 (k : J × Fin (batch G)) :
    (J → Extension (batch G) δ) →ₗ[𝓞 E] residue1501 E pr l :=
  (Submodule.mkQ (Ideal.span {(modulus pr l : 𝓞 E)})).comp
    ((coeff k.2).comp (LinearMap.proj k.1))

variable [Fintype J] (i : Alphabet d) (z : points1499 d p e i → J → Extension (batch G) δ)
  (h : ∀ j b w, coeff b (z w j) = (atom1499 d p e i j).value b (w j))

def prefixTable1501 (k : J × Fin (batch G)) :
    Table E (small1499 d p e i) p.out ((prefixMap1501 pr l coeff k).toAddMonoidHom ∘ z) where
  label w := (atom1499 d p e i k.1).value k.2 (w k.1)
  typed _ _ he := (atom1499 d p e i k.1).typed k.2 (he k.1)
  modulus := modulus pr l
  positive := modulusPositive pr l
  kernel w w' := by
    change _ ↔ modO (modulus pr l) (coeff k.2 (z w k.1)) =
      modO (modulus pr l) (coeff k.2 (z w' k.1))
    rw [h,h]

omit [IsGalois ℚ E] in
theorem prefixTests1501 :
    (∑ k, (prefixTable1501 d p e pr l coeff i z h k).test ((G:ℝ)^250)) =
      ∑ j, atomPull1499 d p e i j (pieceTap228 d p (modulus pr l) ((G:ℝ)^250)
        (e.symm (i,j)).1 (e.symm (i,j)).2) := by
  rw [Fintype.sum_prod_type]
  simp only [pieceTap228,map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  erw [atomPull1499,Test.tap,Test.pull_run,Cmd.pull]
  rfl

omit [IsGalois ℚ E] in
theorem prefixList1501 :
    tapList (prefixTable1501 d p e pr l coeff i z h) (fun _ => (G:ℝ)^250) Finset.univ.toList =
      ∑ j, atomPull1499 d p e i j (pieceTap228 d p (modulus pr l) ((G:ℝ)^250)
        (e.symm (i,j)).1 (e.symm (i,j)).2) := by
  rw [tapList,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  exact prefixTests1501 d p e pr l coeff i z h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue1501
#print axioms Erdos366.Skeleton.Neutral.support1501
#print axioms Erdos366.Skeleton.Neutral.prefixOutput1501
#print axioms Erdos366.Skeleton.Neutral.prefixMap1501
#print axioms Erdos366.Skeleton.Neutral.prefixTable1501
#print axioms Erdos366.Skeleton.Neutral.prefixTests1501
#print axioms Erdos366.Skeleton.Neutral.prefixList1501
