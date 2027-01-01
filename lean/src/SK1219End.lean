import SK1218End
import SK1093End
import SK1092End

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


open Finset Cone.Proof
attribute [local instance] Cone.costs
set_option maxHeartbeats 12500000
set_option maxRecDepth 82000

variable {X Y D F : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    [Fintype D] [Fintype F] {L : PriceModel}

theorem floor1219 (A₀ : Env X) (I : D → Sector) (J : F → Sector)
    (b : Body L X) (h₀ : ℝ) (hb : b.Sep) (hb₀ : b + Body.tap L (up h₀) id = b)
    (hh₀ : 0 ≤ h₀) (a : D → ℝ) (r : F → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i)
    (Q : Body L ((X × (D → Y)) × (F → Y))) :
    let B := (A₀.prod (Env.pi (fun i => Env.atom (I i) Y))).prod
      (Env.pi (fun i => Env.atom (J i) Y))
    let f := ∑ i, (Body.tap L (up (a i)) (id : Y → Y)).comap (fun z : D → Y => z i)
    let g := ∑ i, (Body.tap L (up (r i)) (id : Y → Y)).comap (fun z : F → Y => z i)
    let c := ((b.comap Prod.fst + f.comap Prod.snd).comap Prod.fst : Body L ((X × (D → Y)) × (F → Y))) +
      (g.comap Prod.snd + Q)
    (Body.tap L 0 id + c).cost B = c.cost B := by
  intro B f g c
  let Z := (X × (D → Y)) × (F → Y)
  have hf : f.Sep := Body.sep_pi (Y:=fun _ : D => Y)
    (b:=fun j => Body.tap L (up (a j)) id) (fun _ => Body.sep_tap _)
  have hg : g.Sep := Body.sep_pi (Y:=fun _ : F => Y)
    (b:=fun j => Body.tap L (up (r j)) id) (fun _ => Body.sep_tap _)
  have hc : c.Sep := by
    unfold c
    rw [← add_assoc]
    exact ((hb.prod hf).prod hg).add_right Q
  let z : Z → X := fun w => w.1.1
  let y (i : D) : Z → Y := fun w => w.1.2 i
  let v (i : F) : Z → Y := fun w => w.2 i
  have ec : c = b.comap z + (∑ i, Body.tap L (up (a i)) (y i)) +
      ((∑ i, Body.tap L (up (r i)) (v i)) + Q) := by
    simp only [c,f,g,Body.comap_add,Body.comap_sum,Body.comap_tap,Body.comap_comap,
      Function.comp_def,id_eq]
    rfl
  obtain ⟨I₀,hi⟩ := A₀.typed_exists
  let K := Unit ⊕ (D ⊕ F)
  let V : K → Type := Sum.elim (fun _ => X) (fun _ => Y)
  let Z₀ : ∀ i : K, Z → V i := fun i => match i with
    | .inl _ => z
    | .inr (.inl j) => y j
    | .inr (.inr j) => v j
  let tag : K → Sector := Sum.elim (fun _ => I₀) (Sum.elim I J)
  let height : K → ℝ := Sum.elim (fun _ => h₀) (Sum.elim a r)
  have ht (i : K) : B.Typed (tag i) (Z₀ i) := by
    rcases i with _|(j|j)
    · exact fun _ _ h => hi h.1.1
    · exact fun _ _ h => h.1.2 j le_rfl
    exact fun _ _ h => h.2 j le_rfl
  have hz (i : K) : 0 ≤ height i := by
    rcases i with _|(j|j)
    · exact hh₀
    · exact ha j
    exact hr j
  have hu (i : K) : c + Body.tap L (up (height i)) (Z₀ i) = c := by
    rw [ec]
    rcases i with _|(j|j)
    · have h := congrArg (fun t : Body L X => t.comap z) hb₀
      simp only [Body.comap_add,Body.comap_tap,Function.id_comp] at h
      rw [add_right_comm, add_right_comm (b.comap z)]
      exact congrArg (fun t => t + (∑ j, Body.tap L (up (a j)) (y j)) +
        ((∑ j, Body.tap L (up (r j)) (v j)) + Q)) h
    · rw [add_right_comm]
      exact congrArg (· + ((∑ j, Body.tap L (up (r j)) (v j)) + Q))
        (hold1093 (b.comap z) a y j)
    rw [← add_assoc,add_right_comm _ Q]
    exact congrArg (· + Q) (hold1093 (b.comap z + ∑ j, Body.tap L (up (a j)) (y j)) r v j)
  have hd : ∀ s t : Z, (∀ j, Z₀ j s = Z₀ j t) → id s = id t := by
    intro s t e
    exact Prod.ext (Prod.ext (e (.inl ())) (funext fun j => e (.inr (.inl j))))
      (funext fun j => e (.inr (.inr j)))
  have h := assemble1092 B c Z₀ id hc ht hu hz hd
  rw [up_zero,add_comm] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.floor1219
