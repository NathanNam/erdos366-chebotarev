import SK1162Bound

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


open Finset ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs Test1162.fx Test1162.nx
set_option maxHeartbeats 22000000
set_option maxRecDepth 82000
variable {t : ℕ} {T : Fin t → Test1162 E} (c : Cascade1162 T)

omit [IsGalois ℚ E] in
/-- 3542–45. The integer levels determine the entire vertical clock. -/
theorem clock56 (s : ℝ) (k : Fin c.n) :
    clock967 (start1162 c s) s k.castSucc = -((T (c.page k)).level : ℝ)*s := by
  have key (i : ℕ) (hi : i < c.n) :
      (T (c.page ⟨i,hi⟩)).level = (T (c.page ⟨0,c.hn⟩)).level + (i : ℤ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h : i < c.n := Nat.lt_of_succ_lt hi
      rw [c.advance ⟨i,h⟩ ⟨i+1,hi⟩ rfl,ih h]
      push_cast
      ring
  have hk : (T (c.page k)).level = (T (c.page ⟨0,c.hn⟩)).level + (k.val : ℤ) := key k.val k.isLt
  simp only [clock967,start1162,Fin.val_castSucc,hk]
  push_cast
  ring

/-- A listed body tap can be copied at the same site. -/
theorem copy56 {X : Type} {L : PriceModel} (b : List (Body L X))
    (z : Body L X) (hz : z ∈ b) (hd : z+z=z) : b.sum + z = b.sum := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hz
  rw [List.sum_append,List.sum_cons]
  calc
    _ = l.sum + ((z+z)+r.sum) := by ac_rfl
    _ = _ := by rw [hd]

omit [IsGalois ℚ E] in
/-- 3546–47. A single bound before the scale and context choices.
No window price or perturbation inequality is used here. -/
theorem source56 (T' : Fin t → Test1162 E) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : ℝ) (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ)
      (U : L.ι → Type) [∀ j, Finite (U j)] [∀ j, Nonempty (U j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series U)
      (Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => U (m,j)))
      (p : ∀ j, U j → ∀ u, (T' u).X),
      ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) Γ Δ →
      extends1162 L s Δ T' p →
      ∀ u, Γ.At (fun _ => up (-((T' u).level : ℝ)*s-A)) (fun j z => p j z u) := by
  let H := Env.pi (fun u => env1162 (T' u))
  obtain ⟨I,hi⟩ := H.typed_exists
  let W := univ.biUnion fun u => ((T' u).body.map (fun a => -a.1)).toFinset
  obtain ⟨b,hb⟩ := ProbeCalculus.Internal.exists_bound_temp I W
  refine ⟨max 0 b,le_max_left ..,?_⟩
  intro s v κ L U iU nU Γ Δ p hs he u
  let J := {a // a ∈ (T' u).body}
  have : Finite J := (T' u).body.finite_toSet
  let r := -((T' u).level : ℝ)*s - max 0 b
  have ht (a : J) : Γ.At (fun _ => up r) (fun j z => a.val.2 (p j z u)) := by
    have h₁ : Γ.At (fun _ => a.val.1 - up (((T' u).level : ℝ)*s))
        (fun j z => a.val.2 (p j z u)) := by
      apply at_body
      rw [L.eventually_iff]
      filter_upwards [he,hs] with m hm hp
      filter_upwards [hm] with j hj
      obtain ⟨b',e⟩ := hj.2
      rw [(hp j).2,e]
      let f := fun w => ((T' w).body.map fun l =>
        Body.tap ((L.lab m).series.lab j) (l.1 - up (((T' w).level : ℝ)*s))
          (fun x => l.2 (p (m,j) x w))).sum
      let z := Body.tap ((L.lab m).series.lab j) (a.val.1 - up (((T' u).level : ℝ)*s))
        (fun x => a.val.2 (p (m,j) x u))
      have hz : f u + z = f u := by
        apply copy56
        · exact List.mem_map.mpr ⟨a.val,a.property,rfl⟩
        · exact Body.tap_add_self ..
      change (∑ w, f w) + b' + z ≤ (∑ w, f w) + b'
      rw [← add_sum_erase _ f (mem_univ u),add_right_comm _ b' z,
        add_right_comm (f u) _ z,hz]
    apply h₁.cool_on (I:=I)
    · unfold ProbeCalculus.Internal.Ctx.Typed
      rw [L.eventually_iff]
      filter_upwards [he,hs] with m hm hp
      filter_upwards [hm] with j hj
      rw [(hp j).1]
      exact (hi.post (fun x => a.val.2 (x u))).comp hj.1
    · apply Eventually.of_forall
      intro j x hx
      have hw : -a.val.1 ∈ W := mem_biUnion.mpr
        ⟨u,mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.val,a.property,rfl⟩)⟩
      have h := hb x hx _ hw
      simp only [temp_neg] at h
      simp only [temp_up,temp_sub,r]
      linarith only [h,le_max_right (0:ℝ) b]
  have all : Γ.At (fun _ => up r) (fun j z (a : J) => a.val.2 (p j z u)) :=
    at_pi.mpr ht
  exact all.of_factors (.of_forall fun _ x y h =>
    (T' u).sep _ _ (fun a ha => congrFun h ⟨a,ha⟩))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clock56
#print axioms Erdos366.Skeleton.Neutral.copy56
#print axioms Erdos366.Skeleton.Neutral.source56
