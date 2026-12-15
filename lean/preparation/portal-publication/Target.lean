import Mathlib

def wishpool_target_prop : Prop :=
  let Vertices := Bool ⊕ (Fin 7 ⊕ Fin 7)
  let adjacent (u v : Vertices) : Prop :=
    match u, v with
    | .inl b, .inl d => b ≠ d
    | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
    | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
    | .inr _, .inr _ => False
  ∀ χ : SimpleGraph.TopEdgeLabeling (Fin 16) (Fin 3),
    ∃ (c : Fin 3) (f : Vertices ≃ Fin 16),
      ∀ u v, adjacent u v → ((χ.labelGraph c)ᶜ).Adj (f u) (f v)
