import AE21Residue

namespace Erdos366.Primary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
open Erdos366.Diagonal
variable {E : Type} [Field E] [NumberField E] {d n v : ℕ} [NeZero d] [NeZero n] [NeZero v]
  {α : Type} [Fintype α] {δ ε : Type} (b U : Plane)

theorem smaller_tap (hd : d ∣ n) (hv : v ∣ n) (hdv : d ∣ v) (a : α → 𝓞 E) :
    (known S I b U (row (dvd_refl d) a)).pull b (fun _ => coord α (red E hd)) ≤
      known S I b U (row hv a) := by
  refine Probe.le_iff.mpr fun W x hx => ?_
  obtain ⟨ht,ha⟩ := World.has_pull.mp hx
  refine World.has_pull.mpr ⟨ht,World.has_pull.mpr ⟨ht.post_tap (fun _ => coord α (red E hd)),?_⟩⟩
  exact (ha.post_tap (fun _ => red E hdv)).congr (Eventually.of_forall fun j =>
    funext fun w => (row_chain hd hv hdv a (x j w)).symm)

theorem smaller_forms (hd : d ∣ n) (hv : v ∣ n) (hdv : d ∣ v)
    (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε) :
    (forms S I b (dvd_refl d) g w k).pull b (fun _ => coord α (red E hd)) ≤
      forms S I b hv g w k := by
  unfold forms
  induction k with
  | nil => rw [List.foldr_nil,List.foldr_nil,Probe.pull_tap]
  | cons j l ih =>
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup]
    exact sup_le_sup ih (smaller_tap b _ hd hv hdv _)

theorem smaller_graph (hd : d ∣ n) (hv : v ∣ n) (hdv : d ∣ v)
    (a : δ → α → 𝓞 E) (l : List δ) (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε) :
    (graph S I b U (dvd_refl d) a l g w k).pull b (fun _ => coord α (red E hd)) ≤
      graph S I b U hv a l g w k := by
  unfold graph
  rw [Probe.pull_sup]
  exact sup_le_sup (smaller_forms b hd (dvd_refl n) hd _ _ _) (smaller_forms b hd hv hdv _ _ _)

theorem forms_floor (hd : d ∣ n) (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε) :
    Probe.tap b ≤ forms S I b hd g w k := by
  unfold forms
  induction k with
  | nil => exact le_rfl
  | cons j l ih => exact ih.trans le_sup_left

end
end Erdos366.Primary
