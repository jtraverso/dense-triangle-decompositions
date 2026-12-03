# Correspondencia formal

La compilación reanudada terminó el 3 de diciembre de 2026 con Lean 4.35.0-rc3. Cubrió 357 módulos del proyecto. El registro contiene seis intentos fallidos y una ejecución final que reutilizó artefactos de los anteriores. Los 16 informes de la auditoría agregada de esa ejecución enumeran `propext`, `Classical.choice` y `Quot.sound`. El registro informa por separado de los mismos axiomas para la declaración de holgura cero. Una comprobación independiente del borrador 0.3 cubre las dos desigualdades aritméticas del Corolario 2.3.

| Manuscrito | Declaración representativa |
| --- | --- |
| Teoremas 1.1–1.2 y Corolario 1.3 | `paperC_exact_sts_codegree_threshold`, `paperC_complete_sts_face_stability`, `paperC_complete_sts_maximal_obstruction` |
| Proposición 2.2 | `paperC_four_class_obstruction` |
| Corolario 2.3, aritmética | `complete_forcing_order_arithmetic`, `complete_stability_order_arithmetic` |
| Teorema 3.1, holgura positiva | `paperC_mixed_stability`, `lee_aligned_extractions_from_slack` |
| Teorema 3.1, holgura cero | `lee_zero_slack_stability` sobre `univ`, con cero diferencias de esqueleto y caras |
| Teorema 4.1 | `paperC_nonaligned_lee_existence` |
| Teorema 5.1 y Corolario 5.2 | `placement_universal_grouped_certificate`, `three_block_universal_grouped_certificate`, `four_block_universal_grouped_certificate` |
| Sección 6 | `SlackTransfer.fixed_repair_completion_with_prescriptions`, `SlackTransfer.transfer_with_two_charges` |

El [archivo de auditoría](lean/PaperCAxiomAudit.lean), el [registro de compilación](evidence/rebuild.log), el [registro de fuentes](evidence/source-receipt.json) y el [estado de salida](evidence/build-status.json) identifican el alcance de las comprobaciones. Las [instrucciones de compilación](README.es.md) enumeran las dependencias precompiladas.

El Teorema 5.1 y el Corolario 5.2 usan refinamientos propios de cada anfitrión y cotas externas uniformes. La equivalencia se afirma para el refinamiento elegido. El [módulo aritmético](lean/CompleteOrderArithmetic.lean) comprueba los dos cortes de orden y los fallos admisibles inmediatamente anteriores. El Corolario 2.3 escrito combina esas desigualdades con el umbral del Teorema 1.1 del artículo A y el orden \(54\cdot10^9\) para la generación ordinaria del [puente de caracteres](lean/PaperACharacter.lean#L60-L79). Las declaraciones aritméticas cubren los criterios de densidad. La combinación del corolario se demuestra en el manuscrito.
