# Artículo D · Suplemento en Lean

[English](README.md) · [Correspondencia con el manuscrito](FORMAL_CORRESPONDENCE.es.md) · [Artículo D](https://doi.org/10.5281/zenodo.25852581)

El punto de entrada es [PaperD.lean](lean/PaperD.lean). El árbol de fuentes contiene las demostraciones reutilizadas de los proyectos anteriores. Los únicos paquetes externos son Mathlib y sus dependencias habituales. Las condiciones sobre el complejo, la holgura y el empaquetamiento son hipótesis matemáticas de los enunciados. La compilación no depende de objetos precompilados del proyecto.

Se usa Lean 4.35.0-rc3 con Mathlib en c55e6e786f49471c72fbddbec5415808896aec1e. El [registro de dependencias](dependencies.json) fija las revisiones de Mathlib y de los ocho paquetes de su manifiesto de Lake. Deben estar todos en el mismo directorio de paquetes de Lake con la caché de compilación correspondiente de Mathlib. Desde 05_formalization/lean, para que Elan seleccione la versión local, se ejecuta

    python rebuild.py /ruta/absoluta/a/.lake/packages /ruta/absoluta/a/nueva-salida

La ruta de salida debe ser nueva y estar fuera de lean. Tras una interrupción, el mismo comando con --resume comprueba el inventario de entradas y los hashes de los módulos terminados. Se debe ejecutar Python sin optimización. El programa invoca Lean directamente con una ruta de búsqueda restringida. El registro final contiene las firmas y los informes de axiomas.

## Atribución

Q. Liu, [Fractional triangle decompositions of balanced tripartite graphs](https://github.com/thriller1982/fractional-tripartite-triangles/tree/99ee6fcb5126121c02a39c4e3cf370cc9ad32986), [versión 1.2.0](https://doi.org/10.5281/zenodo.25654564), CC BY 4.0. Tripartite/Incidence.lean y los argumentos tripartitos reunidos en WeightedCheck.lean adaptan ese desarrollo. Se añaden los argumentos sobre demandas y complejos. Véase LICENSE-Liu.

El suplemento incorpora fuentes de la [formalización de DLP](https://github.com/jtraverso/dlp-triangle-decompositions-lean/tree/73bdcd7dd36c02062a86f8d7e1f771c8e376b34c) del autor, de los [artículos anteriores](https://github.com/jtraverso/dense-triangle-decompositions) y del proyecto de absorción tipada. Véanse las licencias en lean. La declaración clippedRadius denota la función racional explícita. El nombre radius denota el supremo universal en DLP.LiuBridge y la cota para prescripciones en DLP.Prescription.
