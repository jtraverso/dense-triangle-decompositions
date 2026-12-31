# Enunciados y declaraciones de Lean

La importación conjunta [PaperD.lean](lean/PaperD.lean) consulta las declaraciones siguientes.

| Manuscrito | Declaración | Fuente |
| --- | --- | --- |
| Teorema 1.1, caja cerrada | `DLP.LiuBridge.Global.best_explicit_box` | [Explicit](lean/Explicit.lean#L18) |
| Teorema 1.1, cota inferior | `DLP.LiuBridge.Global.best_explicit_lower` | [Explicit](lean/Explicit.lean#L26) |
| Teorema 1.1, dos cotas | `DLP.LiuBridge.Global.radius_bounds` | [Global](lean/Global.lean#L1253) |
| Teorema 1.1, punto de cruce | `DLP.LiuBridge.Global.crossover` | [Explicit](lean/Explicit.lean#L31) |
| Teorema 1.1, límite en uno | `DLP.LiuBridge.Global.ratio_at_one` | [Global](lean/Global.lean#L1266) |
| Teorema 1.1, coeficiente óptimo | `DLP.LiuBridge.Global.optimal_linear` | [Global](lean/Global.lean#L1274) |
| Teorema 1.2, límite en cero | `DLP.LiuBridge.universal_half` | [Rows](lean/Rows.lean#L1617) |
| Teorema 1.2, holgura explícita | `DLP.LiuBridge.Global.effective_half` | [Explicit](lean/Explicit.lean#L61) |
| Corolario 2.2, umbral | `DLP.LiuBridge.fractional_sts_eq` | [WeightedCheck](lean/WeightedCheck.lean#L987) |
| Proposición 8.1, maximizador y cotas | `DLP.Extensions.demand_optimum` | [Extensions](lean/Extensions.lean#L703) |
| Sección 8, demandas unitarias | `DLP.R10.mixed_optimum` | [MixedGibbs](lean/MixedGibbs.lean#L677) |
| Sección 8, cota superior del conteo | `DLP.R10.mixed_count_upper` | [MixedGibbs](lean/MixedGibbs.lean#L768) |
| Teorema 8.3, respuesta a un empaquetamiento | `DLP.Prescription.packing_response` | [Prescription](lean/Prescription.lean#L466) |

Las Secciones 5–7 del artículo usan subsucesiones. La demostración formal obtiene la misma cota para holguras pequeñas mediante estimaciones finitas.

En la Proposición 8.1, `demand_optimum` da un maximizador positivo y cotas para sus pesos y potenciales. La unicidad se deduce por separado. Como toda demanda es positiva, al dividir la fila $e$ de la matriz de incidencia por $b_e$ se obtiene un sistema equivalente con cargas unitarias. Esta [normalización](lean/Extensions.lean#L548) conserva el conjunto factible y la función objetivo. Se aplica entonces la concavidad estricta en la forma de [entropy_maximizer_unique](lean/R10EntropyInterior.lean#L89).

En el Teorema 8.3 el vector $y$ de `packing_response` satisface $M_0 y=z$. La inyectividad da la unicidad, por lo que el producto escalar del enunciado formal es la forma cuadrática de (36). La demostración en [Response](lean/Response.lean) controla las sumas de valores absolutos por columna fuera de las estrellas de los dos extremos. El artículo conserva esta constante mayor en el [radio explícito para el empaquetamiento](lean/Prescription.lean#L356).
