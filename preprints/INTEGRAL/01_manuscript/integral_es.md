# Descomposiciones enteras en triángulos en complejos simpliciales densos

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Artículo A · Preprint 1.0 · 28 de noviembre de 2026  
DOI 10.5281/zenodo.24611003

## Resumen

Determinamos cuándo las aristas de un grafo denso admiten una partición en triángulos de una familia prescrita. En el interior de la región optimizada de densidad fraccional, existe tal descomposición exactamente cuando el vector de unos de las aristas pertenece al retículo entero generado por los triángulos permitidos. Este retículo tiene índice a lo sumo dos en el retículo de divisibilidad ordinaria. En el caso de índice dos, los coeficientes impares de cualquier prueba módulo cuatro corresponden a las aristas de un mismo corte. El corte y tres caras permitidas sobre cuatro vértices determinan la obstrucción del cuarto triángulo. La prueba utiliza una presentación acotada del retículo ordinario y absorbedores locales distribuidos en cuatro capas. En particular, en un complejo compatible existe una descomposición que evita todas salvo, a lo sumo, una de las caras de cualquier familia de grado suficientemente pequeño en cada arista.

MSC 2020: 05B30, 05C70. Palabras clave: descomposición en triángulos, complejos simpliciales, retículos de incidencia, absorción refinada.

## 1. Triángulos permitidos y divisibilidad

Supongamos que un grafo contiene las aristas $ab,bc,ca$. Una descomposición ordinaria puede usar $abc$ como bloque. En un complejo simplicial solo puede hacerlo si también está presente la cara $abc$. Suprimir esa cara conserva tanto los grados como el número total de aristas. El retículo generado por las caras permitidas recoge la obstrucción aritmética adicional.

Sean $G=(V,E)$ el esqueleto sobre $n$ vértices etiquetados, $\mathcal T$ el conjunto de sus triángulos y $H\subseteq\mathcal T$ la familia de caras permitidas. El vector de incidencia $c(T)\in\mathbb Z^E$ vale uno en las tres aristas de $T$ y cero en las demás. Comparamos los retículos
$$
\begin{aligned}
 L&=\sum_{T\in H}\mathbb Z c(T),\\
 B&=\{f\in\mathbb Z^E:\ \sum_{e\ni v} f_e\equiv0\pmod2\ (v\in V),
                       \quad \sum_{e\in E}f_e\equiv0\pmod3\}.
\end{aligned}
$$
Cada triángulo aporta dos en cada uno de sus vértices y tres a la suma total. Por tanto, $L\subseteq B$. Una descomposición expresa $\mathbf1_E$ como suma de columnas permitidas con coeficientes cero o uno. La pertenencia a $L$ también admite coeficientes negativos.

Para $uv\in E$, sea $E_{uv}=\{w:uvw\in H\}$. Suponemos $d_1,d_2\ge0$ y
$$
 \delta(G)\ge(1-d_1)n,\qquad
 |(N(u)\cap N(v))\setminus E_{uv}|\le d_2 n\quad(uv\in E).
 \tag{1}
$$
La segunda cota cuenta caras ausentes entre los vecinos comunes. Un vértice excluido por falta de una arista no cuenta como cara ausente. Delcourt, Lesgourgues y Postle [1] prueban la factibilidad fraccional para la región con interceptos $0.21$ y $0.27$. La Proposición 1.2 proporciona un entorno uniforme de demandas factibles en la región más amplia
$$
 \alpha=137/637,\qquad \beta=137/500,\qquad
 d_1/\alpha+d_2/\beta\le1-\sigma. \tag{2}
$$

**Teorema 1.1.** Para todo $\sigma>0$ existe $N(\sigma)$ tal que, para cada $n\ge N(\sigma)$ y cada $(G,H)$ que satisfaga (1) y (2), se cumple lo siguiente. El cociente $B/L$ tiene orden a lo sumo dos. Si tiene orden dos, existe un homomorfismo $\ell:\mathbb Z^E\to\mathbb Z/4$ que sobre $B$ toma valores en $\{0,2\}$ y cumple
$$
 f\in L\quad\Longleftrightarrow\quad \ell(f)=0\qquad(f\in B).
 \tag{3}
$$
Las aristas de $G$ admiten una descomposición en elementos de $H$ si y solo si $\mathbf1_E\in L$.

Para aplicar el criterio a $\mathbf1_E$, se comprueba primero que todos los grados sean pares y que $3$ divida a $|E|$. La ecuación (3) somete los vectores que cumplen estas condiciones a una prueba adicional. El ejemplo de cuatro colores de Lee [3, Proposición 1.7] muestra cómo aparecen obstrucciones al prohibir caras incluso en el esqueleto completo. Nuestras hipótesis permiten esqueletos incompletos y prescinden de una coloración.

Para descomposiciones ordinarias, Delcourt y Postle [6, Teorema 1.8] prueban la cota óptima $3n/4$ de grado mínimo. Cuando todas las caras están permitidas, nuestra hipótesis de grado es más fuerte. Aquí debemos determinar el retículo de aristas cuando faltan tanto aristas como caras. Keevash [7, Teorema 3.1] emplea también un criterio de pertenencia al retículo, bajo hipótesis de regularidad y extensión. Glock, Kühn, Lo y Osthus [8, Teorema 4.7] usan la divisibilidad ordinaria y sus condiciones de supercomplejo. El complejo de cuatro colores de la Sección 7 cumple nuestras cotas y la divisibilidad ordinaria, pero carece de descomposición permitida. Aun después de agregar una cara $123$ para hacerlo compatible, existe una configuración enraizada sin extensiones. Tomemos raíces $v,a_0,\ldots,a_3$ en partes distintas del esqueleto, con $v$ de color cero y $a_i$ de color $i$. Extender la configuración mediante $z$ exige las cuatro caras $va_i z$. Si $z$ tiene color $i$, la cara $va_i z$ está prohibida. La absorción tipada anterior para triángulos prescritos [9] supone un cubrimiento difuso y abundancia de ciertas configuraciones locales. Aquí los conteos de las Secciones 2 y 3 deducen esa abundancia de (1) y (2). El artículo de enumeración (artículo B [11]) emplea la reserva dispersa de la Sección 6. El suplemento común [4] identifica los enunciados Lean de ambos artículos.

### 1.1. Factibilidad fraccional para los nuevos interceptos

El Teorema 1.4 de [1] enuncia el resultado fraccional con los dos interceptos decimales anteriores. Su Corolario 1.6 utiliza la reducción de Lee para hipergrafos 3-uniformes de cogrado mínimo $(3/4+\epsilon)n$. Aquí (3) comprueba el retículo de las caras especificadas en un esqueleto que puede ser incompleto. Tras [1, Teorema 1.4], los autores observan que la redistribución de primer orden permite un intercepto del grafo próximo a $0.215$. Con las mismas cotas de transferencia verificamos dos interceptos exactos y un margen uniforme para demandas no constantes. En el triángulo cerrado de [1, Teorema 1.4], al evaluar en los interceptos se obtiene que el máximo de $d_1/\alpha+d_2/\beta$ es $\max\{13377/13700,135/137\}=135/137$.

**Proposición 1.2.** Bajo (1) y (2), sea $h=\alpha\sigma$. Todo vector de demandas $b$ que cumpla $|b_e-1|\le h/(2+h)$ es el vector de cargas de una ponderación no negativa de las caras permitidas.

**Demostración.** Sea $\phi$ una ponderación dual de las aristas cuya suma en cada cara permitida es no negativa. Supongamos primero que $\phi_e\ne0$ para toda arista $e$. Una arista es roja si $\phi_e<0$ y azul en caso contrario. Para una arista roja $uv$ con $\phi_{uv}=-w$, ordenamos los extremos según el número de aristas rojas incidentes. Al dividir ambos grados por $n$ obtenemos $0<y\le x<1$, con $x$ en $u$. Para una ponderación con suma no negativa en cada cara permitida, DLP [1, Proposición 3.2] da $\mathrm{ch}_F^\phi(e)\ge0$ en cada arista azul, que por tanto transfiere a lo sumo su peso inicial. La Proposición 3.3 de [1] supone $(d_1,d_2)\in(0,1]\times[0,1]$, (1) y una ponderación de este tipo que no se anula en ninguna arista. Para la carga total recibida $\Delta_\phi(uv)$ da $\Delta_\phi(uv)/w\ge F$, con $0<y\le x<1$ y $x+y\le1+d_2$. Un grafo simple que cumple (1) satisface $d_1\ge1/n$. Los interceptos decimales aparecen en [1, Proposición 3.4], donde DLP acotan inferiormente la función $F$. Con $d=d_1+d_2$, $a=1-d_1$ y $z_+=\max(z,0)$, su forma normalizada es
$$
 F=\left(\frac1{2(1+d_2-x)}+\frac1{2y}-\frac1{2x}\right)(x-d)_+
    +\frac{(y-d)_+}{2(1+d_2-y)}+\frac{a-d}{2x}.
$$
Para holgura cero, (2) equivale a $d\le\beta a$, pues $\alpha=\beta/(1+\beta)$. Si $x\le d$, entonces $F=(a-d)/(2x)\ge1$, ya que $3d\le a$. En el otro caso ponemos $r=\sqrt{(x-d)/a}$ y $v=a-(y-d)_+$. Así, $0\le r<1$, $v>0$ y $y+v\le a+d$. Al agrupar los términos de $F$ obtenemos
$$
 2F+2=\frac{x-d}{1+d_2-x}+\frac{ar^2}{y}+\frac a v+\frac a x.
$$
El primer término es $r^2/(1-r^2)$. Por la desigualdad de Cauchy, la suma de los dos términos centrales es al menos $a(r+1)^2/(y+v)$, y además $a/x=1/(r^2+d/a)$. Al sustituir $d/a\le\beta$, probar $F\ge1$ se reduce a verificar
$$
 H(r)=\frac{r^2}{1-r^2}+\frac{(1+r)^2}{1+\beta}+\frac1{r^2+\beta}\ \ge 4 .
$$
Para $\beta=137/500$, al multiplicar $H-4$ por el factor positivo $637(1-r^2)(500r^2+137)$ obtenemos el polinomio
$$
 \begin{aligned}
 P(r)={}&-250000r^6-500000r^5+1524000r^4+363000r^3\\
        &-906155r^2+137000r+37924.
 \end{aligned}
$$
Certificamos la positividad con polinomios de Bernstein. Dividimos $[0,1]$ en los puntos $1/4,3/8,7/16,15/32,1/2$. En cada intervalo $[l,l+w]$ desarrollamos $P(l+wu)=\sum_{j=0}^6 c_j u^j$. Sus coeficientes de Bernstein son $b_i=\sum_{j\le i}c_j\binom ij/\binom6j$. Las funciones de la base $\binom6i u^i(1-u)^{6-i}$ son no negativas y suman uno. Basta comprobar el menor coeficiente de cada intervalo.

| Intervalo de $r$ | Menor coeficiente de Bernstein |
| --- | --- |
| $[0,1/4]$ | $6813439/256$ |
| $[1/4,3/8]$ | $110561071/16384$ |
| $[3/8,7/16]$ | $924809479/1048576$ |
| $[7/16,15/32]$ | $2347234711/67108864$ |
| $[15/32,1/2]$ | $439087613/12582912$ |
| $[1/2,1]$ | $979$ |

Tabla 1. Mínimos exactos de los siete coeficientes en cada intervalo. Todos son positivos, por lo que la representación de Bernstein da $P(r)>0$ en todo $[0,1]$.

Para recuperar la holgura positiva, aumentamos $d_1$ en $h$. El nuevo punto permanece en la región cerrada. Al devolver $d_1$ a su valor original, el último término de $F$ aumenta en $h/x$ y los términos con parte positiva solo pueden aumentar. Por tanto, el valor original de $F$ es al menos $1+h$. Sumando los pesos redistribuidos con $M=\sum_e(-\phi_e)_+$ y $S=\sum_e\phi_e$ resulta $S\ge hM\ge0$. Para $\rho=h/(2+h)$ obtenemos
$$
 \sum_e b_e\phi_e\ge S-\rho\sum_e|\phi_e|
       =(1-\rho)S-2\rho M\ge0.
$$
Para una ponderación dual arbitraria $\phi$ con suma no negativa en cada cara permitida y cualquier $\varepsilon>0$, DLP [1, Proposición 2.3] proporciona otra ponderación $\phi'\ge\phi$ con esa propiedad, que no se anula en ninguna arista y satisface $\sum_e(\phi'_e-\phi_e)\le\varepsilon$. El argumento anterior da $\langle b,\phi'\rangle\ge0$. Como $0<b_e\le1+\rho$ y cada incremento es no negativo,
$$
 0\le\langle b,\phi'-\phi\rangle
   \le (1+\rho)\sum_e(\phi'_e-\phi_e)\le(1+\rho)\varepsilon .
$$
Por tanto, $\langle b,\phi\rangle\ge-(1+\rho)\varepsilon$. Al hacer $\varepsilon\downarrow0$ obtenemos $\langle b,\phi\rangle\ge0$ para toda ponderación dual. El lema de Farkas da $Aw=b$ con $w\ge0$. $\square$

Como comparación, la minimización numérica para $\beta=137/500$ da $\min H-4\approx 2.85\times10^{-4}$. Variando $\beta$ se obtiene una frontera numérica próxima a $0.27405249$ para esta estimación univariada, unos $0.00005249$ por encima del intercepto certificado. Una cota superior exacta para este certificado se obtiene con $r=46872/100000$: en $\beta=274053/10^6$ la sustitución directa da $H(r)<4$. Ambos términos que dependen de $\beta$ decrecen con $\beta$, por lo que la desigualdad falla para todo valor mayor. Como observaron DLP después de [1, Teorema 1.4], su regla de primer orden ya da un intercepto del grafo cercano a $0.215$. El cálculo exacto certifica el aumento simultáneo del intercepto de caras ausentes y el margen de demanda.

## 2. Dos descomposiciones sobre seis vértices

Un absorbedor de un triángulo $T$ es un grafo auxiliar $J$ disjunto en aristas de $T$, provisto de descomposiciones permitidas de $J$ y de $J\cup E(T)$. Restando los vectores de incidencia de las descomposiciones se obtiene $c(T)\in L$. Un absorbedor de pares cumple la misma función para $c(T)+c(U)$. Usaremos la siguiente construcción sobre seis vértices. Lee [3, Sección 4] utiliza transformadores para el transporte de raíces. Aquí las cotas conjuntas de grado garantizan suficientes elecciones.

Tomemos las raíces $abc$ y $ayz$ y un sexto vértice $x$. Cada fila de la Tabla 2 da una partición de las aristas indicadas. Basta que las raíces sean triángulos del grafo.

| Modo | Caras permitidas | Aristas cubiertas |
| --- | --- | --- |
| Inactivo | $xbz,\ xyc$ | $J=\{xb,xc,xy,xz,bz,cy\}$ |
| Activo | $abz,\ ayc,\ xbc,\ xyz$ | $J\cup E(abc)\cup E(ayz)$ |

Tabla 2. Cada arista privada aparece una vez en cada fila. Intercambiar $b,y$ y $c,z$ conserva las dos listas de caras.

Dos triángulos del grafo son compañeros robustos si comparten exactamente un vértice y admiten, en algún orden de la Tabla 2, al menos $\kappa n$ elecciones de $x$, donde $\kappa=10^{-4}$. Denotamos por $\Gamma$ el grafo no dirigido así definido sobre $\mathcal T$. Necesitamos muchos compañeros que pasen por un vértice dado.

Escribimos $c_0=1-2d_1-d_2$ y $\gamma=1-4d_1-3d_2$. Para intersectar conjuntos de extensiones de $r$ pares con $k$ extremos distintos, exigimos primero adyacencia a los $k$ vértices y excluimos luego las caras ausentes de cada uno de los $r$ pares. La cota inferior es $(1-kd_1-rd_2)n$. Los márgenes se obtienen evaluando funciones afines en los vértices del triángulo cerrado de (2).

| $(d_1,d_2)$ | $1-2d_1-d_2$ | $1-4d_1-3d_2$ | $1-4d_1$ |
| --- | --- | --- | --- |
| $(0,0)$ | $1$ | $1$ | $1$ |
| $(137/637,0)$ | $363/637$ | $89/637$ | $89/637$ |
| $(0,137/500)$ | $363/500$ | $89/500$ | $1$ |

Tabla 3. En particular, $c_0\ge11/20$ y $\gamma\ge89/637$. La última columna cuenta vecinos comunes del grafo cuando se prescriben cuatro adyacencias.

Fijemos $abc$, el vértice compartido $a$ y el orden $b,c$. Para cada $y\in E_{ac}\setminus\{a,b,c\}$ elegimos
$$
 x\in X=(E_{bc}\cap E_{yc})\setminus\{a,b,c,y\},\qquad
 z\in E_{ab}\cap E_{xy}\cap E_{xb}
$$
con $z$ distinto de los cinco vértices ya elegidos. La segunda intersección involucra cuatro extremos. Así, $|X|\ge(2c_0-1)n-4$ y cada $x$ da al menos $\gamma n-5$ elecciones de $z$. Sea $Z$ el conjunto de $z$ con al menos $\kappa n$ testigos. Al contar los mismos pares ordenados en el orden inverso resulta
$$
 |X|(\gamma n-5)\le |Z|\,|X|+\kappa n^2.
$$
Como $|X|\ge0.09n$ para $n$ grande, obtenemos $|Z|\ge qn$, con $q=\gamma-1/100$. Cada $z\in Z$ hace de $ayz$ un compañero robusto en la orientación fijada.

## 3. Cuatro capas y transporte de raíces

Partimos de $\mathcal E_0=H$. Para $1\le j\le4$, fijamos $\varepsilon=10^{-5}$ y definimos
$$
 \mathcal E_j=\mathcal E_{j-1}\cup
 \{T:|\Gamma(T)\cap\mathcal E_{j-1}|\ge\varepsilon n^2\},
 \qquad D_j=\mathcal T\setminus\mathcal E_j .
$$
Calculamos estos conjuntos una sola vez en el complejo original. Si $T$ entra en la capa $j$, elegimos un compañero $U$ de la capa anterior y añadimos $E(U)$ y las seis aristas privadas de la Tabla 2 a un absorbedor de $U$. Cuando el par está inactivo, activamos el absorbedor de $U$; cuando el par está activo, lo desactivamos. Ambas descomposiciones cubren $U$ una vez. Una cara permitida admite el absorbedor vacío. La inducción cuesta a lo sumo $9j$ aristas privadas y, por tanto, a lo sumo $36$ en $\mathcal E_4$.

Para $T\in D_j$ hay menos de $\varepsilon n^2$ compañeros en $\mathcal E_{j-1}$. Fijado el vértice compartido, cada compañero sin ordenar aparece en a lo sumo dos pares ordenados $(y,z)$. Sea $\rho_{\rm row}=1/200$. A lo sumo $(2\varepsilon/\rho_{\rm row})n$ valores de $y$ tienen más de $\rho_{\rm row} n$ compañeros en la capa fácil anterior. Tras excluirlos junto con las raíces quedan al menos $(27/50)n$ valores de $y$. Cada uno admite al menos $(q-\rho_{\rm row})n>(3/25)n$ elecciones de $z$ que dan un compañero en $D_{j-1}$, donde $D_0=\mathcal T\setminus H$.

**Lema 3.1.** Dos raíces de $D_1$ con exactamente un vértice común admiten un transformador con $15$ aristas privadas. Dos raíces de $D_2$ disjuntas en aristas admiten un absorbedor de pares con a lo sumo $60$ aristas privadas.

**Demostración.** Para la primera afirmación escribimos las raíces como $abc,ab'c'$. Elegimos $y$ en ambos conjuntos de extensiones de $ac,ac'$ tras excluir las filas excepcionales de ambas raíces. Quedan al menos $(2c_0-1-4\varepsilon/\rho_{\rm row})n-O(1)$ posibilidades. En cada fila, al menos $(q-\rho_{\rm row})n$ elecciones de $z$ forman una cara prohibida por $ay$. Cada candidato $z$ es vecino común de $a,y$ porque su compañero $ayz$ es triángulo del grafo. La pertenencia a $D_0$ indica que falta su cara. Ambos conjuntos de candidatos están, pues, contenidos en $(N(a)\cap N(y))\setminus E_{ay}$, de tamaño a lo sumo $d_2n$. La intersección tiene al menos $(2q-2\rho_{\rm row}-d_2)n\ge(13/250)n$ vértices. Un compañero común $ayz$, sus tres aristas y las seis aristas privadas de cada uno de los dos dispositivos dan $3+6+6=15$. Al activar solo uno de ellos se cubre la raíz externa correspondiente.

Sean ahora $F,F'\in D_2$ disjuntos en vértices. Elijamos anclas $a\in F$ y $b\in F'$ y un compañero $U\in D_1$ de $F$ en $a$. Las filas buenas en $a$ para $F$ y en $b$ para $F'$ admiten al menos $(2\cdot27/50-1)n$ elecciones comunes de $p$. Para cada $p$, la primera fila da $r$ con $apr\in D_1$ y la segunda da $s$ con $bps\in D_1$. Cada fila permite más de $3n/25$ elecciones del último vértice. Elegimos $p,r,s$ fuera de ambas raíces y de $U$, con $r,s$ distintos. Así, $U,apr$ solo comparten $a$, $apr,bps$ solo comparten $p$ y $bps,F'$ solo comparten $b$. Tres transformadores y las seis aristas de conexión transportan $U$ a $F'$ con un costo de $51$ aristas. Las filas en $a$ son las de $F$. Para el primer transformador basta que su compañero $U$ pertenezca a $D_1$.

![Figura 1. El compañero $U$ se transporta a través de tres vértices compartidos. Las filas de las raíces originales $F,F'$ proporcionan el vértice común $p$ y los dos triángulos internos.](figures/transport.pdf)

Añadimos el dispositivo de seis aristas del par $(F,U)$ y las tres aristas de $U$. En el modo inactivo, el transformador cubre $U$. En el activo, el primer dispositivo cubre $F$ y $U$, y el transformador cubre $F'$. El costo es $6+3+51=60$. Si $F,F'$ comparten un vértice, lo tomamos como $a$ y transportamos $U$ directamente a $F'$.

Para realizar elecciones nuevas, un conjunto prohibido $S$ elimina $|S|$ candidatos en una fila. Evitar aristas ya usadas de un grafo $D$ en $k$ vértices prescritos elimina a lo sumo $k\Delta(D)$ más. En particular, el testigo $x$ evita cuatro vecindades usadas. En un conjunto cuadrático de compañeros, las exclusiones en ambos extremos y la arista usada $yz$ cuestan en conjunto a lo sumo $3((|S|+3\Delta(D))n+n\Delta(D)/2)$. Estas estimaciones permiten todas las elecciones anteriores para presupuestos fijos de vértices y grado suficientemente pequeños. También justifican la elección de aristas nuevas en la inducción del absorbedor individual. $\square$

Por ejemplo, antes de las colocaciones acotadas podemos imponer $|S|+\Delta(D)\le10^{-9}n$. Entonces $3(|S|+7\Delta(D)/2)n$ es menor que $\varepsilon n^2$. Un testigo pierde a lo sumo $|S|+4\Delta(D)+O(1)$ de sus $\kappa n$ opciones. En la comparación sobre la arista compartida se alcanza la cota $2q-2\rho_{\rm row}-d_2\ge13/250$ en el vértice $(0,137/500)$ de la región cerrada; para las elecciones nuevas quedan $13n/250$ candidatos. Dos triángulos distintos disjuntos en aristas tienen cero o un vértice común, los dos casos tratados.

**Lema 3.2.** Si $D_4$ no es vacío, entonces $|D_2|\ge n^3/200$ para $n$ suficientemente grande.

**Demostración.** Fijemos una raíz de $D_4$ y uno de sus vértices. Para al menos $(27/50)n$ elecciones de $y$ tomamos un compañero en $D_3$ que contenga a $y$. Anclamos la segunda elección en $y$. Hay al menos $(27/50)(3/25)n^2$ elecciones ordenadas para los otros dos vértices de un triángulo de $D_2$. Dividimos por dos por el orden y por tres por las posibles anclas $y$. El coeficiente es $(27/50)^2(3/25)/6>1/200$. A lo sumo $(|S|+\Delta(D))n^2/2$ triángulos cortan a $S$ o usan una arista de $D$. $\square$

## 4. Columnas ordinarias y el bit adicional

El resultado de Wilson sobre matrices de inclusión [10] da las condiciones aritméticas para el esqueleto completo. En el esqueleto denso necesitamos una elección de generadores que también acote el tamaño del conmutador de paridad. Sea $u_e$ el vector unitario de una arista y fijemos $e_0\in E$. En un $K_4$ ordinario, sumar las columnas de los dos triángulos que pasan por una arista y restar las otras dos da el doble de la diferencia entre los vectores unitarios de dos aristas opuestas. Para dos aristas incidentes elegimos una arista opuesta común en sendas copias de $K_4$. El margen de cuatro vecindades de la Tabla 3 lo permite. Por sustracción expresamos el doble de la diferencia de las aristas incidentes usando a lo sumo ocho columnas con signo. Como $G$ tiene diámetro a lo sumo dos, bastan tres pasos entre aristas consecutivas incidentes para unir dos aristas cualesquiera. Así podemos representar
$$
 g_e=2(u_e-u_{e_0})\quad(e\ne e_0),\qquad g_0=6u_{e_0}
$$
con costos $24$ y $18$, respectivamente. Para $g_0$ tomamos dos veces un triángulo que pase por $e_0$ y corregimos las otras dos aristas incidentes. Si $2z\in B$, la condición sobre el total da $3\mid\sum_e z_e$, por lo que
$$
 2z=\sum_{e\ne e_0}z_e g_e+\frac{\sum_e z_e}{3}g_0.
$$
Fijar las listas que dan estas representaciones define una representación aditiva $Q_{\rm ev}$ de los vectores pares de $B$ con costo a lo sumo $15\|2z\|_1$.

Elegimos un árbol de búsqueda en anchura. Cada arista $e$ exterior al árbol determina un ciclo fundamental $C_e$ de longitud $3$, $4$ o $5$. Añadimos $2t_eu_{e_0}$, con $0\le t_e\le2$, para obtener una suma múltiplo de tres. Llamemos $H_e$ a la columna resultante. Módulo dos podemos rellenar un ciclo de cuatro aristas uniéndolas a un vecino común. En un ciclo de cinco sustituimos tres aristas consecutivas por un camino de dos a través de un vecino común de los cuatro vértices y rellenamos el ciclo restante de cuatro. Así, a lo sumo siete triángulos representan $C_e$ módulo dos. Corregimos el error par mediante $Q_{\rm ev}$ y obtenemos para $H_e$ una lista con signo $Q_e$ de costo a lo sumo $7+15(9+21)=457$.

Para $f\in B$ restamos $H_e$ en las coordenadas impares exteriores al árbol. El vector de paridades restante es un bosque de grados pares y, por tanto, vacío, pues todo bosque con aristas tiene una hoja. Corregimos el resto par con $Q_{\rm ev}$ y llamamos $Q(f)$ a la lista obtenida. Esto prueba la generación por columnas ordinarias.

En $B/L$, todo triángulo de $\mathcal E_4$ tiene clase cero. Si $D_4$ no es vacío, por el Lema 3.2 para dos triángulos de $D_2$ existe un tercer triángulo de $D_2$ disjunto de ambos. Dos aplicaciones del Lema 3.1 muestran que sus clases coinciden, digamos con $g$. Un par disjunto da $2g=0$. Como $D_4\subseteq D_2$, la generación ordinaria implica $[B:L]\le2$. En el caso de índice dos, el carácter del cociente $\chi$ vale uno en $D_4$ y cero en $\mathcal E_4$. Para extender $2\chi$ a pesos de aristas módulo cuatro, elegimos una base de Smith para $B\subseteq\mathbb Z^E$. Cada factor invariante $d$ divide a seis porque $6u_e\in B$ para toda $e$. Así, $\gcd(d,4)\le2$ divide a $2\chi(du)$ y $d\ell(u)=2\chi(du)$ admite solución módulo cuatro en cada dirección de la base. Esto prueba (3).

## 5. Elección de la paridad de una descomposición ordinaria

Asignamos a cada triángulo ordinario el bit $\omega(T)=\mathbf1_{D_4}(T)$ y lo extendemos aditivamente a las listas con signo módulo dos. Si $D_4$ no es vacío y $L=B$, ningún carácter de $B$ induce estos bits, pues se anularía en los generadores permitidos de $L$ y tomaría el valor uno en una raíz difícil. Necesitamos un testigo de tamaño acotado.

Consideramos las relaciones $2Q_e-Q_{\rm ev}(2H_e)$ y $[T]-Q(c(T))$, donde $[T]$ es una lista de un término. La primera tiene costo a lo sumo $1184$. Un triángulo tiene a lo sumo tres coordenadas impares exteriores al árbol y el resto par tiene norma a lo sumo $30$. La segunda prueba cuesta, pues, a lo sumo $1+3\cdot457+15\cdot30=1822$. Si todas las relaciones tienen bit cero, $f\mapsto \omega(Q(f))$ es aditiva: el acarreo al sumar dos coordenadas impares es precisamente la primera relación. Las segundas relaciones dan los bits prescritos en todos los triángulos. La contradicción proporciona una relación impar de tamaño acotado.

Para realizarla sobre aristas, emparejamos las apariciones positivas y negativas de cada arista $uv$. A cada par asignamos un camino nuevo $u x y z v$ y el atajo $u y v$. El triángulo $uvy$ cubre $uv$ y el atajo; $uyx,yvz$ cubren el atajo y el camino largo. Cada triángulo original se convierte en un ciclo de longitud $12$ al que adjuntamos un absorbedor ordinario. En cada aparición comparamos el triángulo original, sus tres modos de camino largo y el modo inactivo del absorbedor con los tres triángulos de atajo y el modo activo. Son particiones de las mismas aristas. Si los bits coinciden en cada comparación, la suma módulo dos cancela los caminos emparejados, de modo que las diferencias entre los modos de los ciclos tienen suma impar. Activamos las apariciones positivas y desactivamos las negativas; luego invertimos la elección. Cada partición cubre cada camino largo compartido una vez. En ambos casos obtenemos dos descomposiciones ordinarias de un mismo grafo acotado con bits opuestos. El número de aristas está acotado por una constante absoluta.

Más precisamente, para la aparición $i$ sean $I_i$ los tres triángulos de atajo, $II_i$ los seis que unen los atajos a los caminos largos, y $O_i,N_i$ los modos inactivo y activo de su absorbedor de ciclo. Las particiones locales son $\{T_i\}\cup II_i\cup O_i$ y $I_i\cup N_i$. Ambas contienen una vez las tres aristas originales, los tres atajos, los tres caminos largos y las aristas del absorbedor. Si los bits de cada comparación coinciden, en $\mathbb Z/2$ se tiene
$$
 \sum_i[\omega(N_i)+\omega(O_i)]
   =\sum_i[\omega(T_i)+\omega(I_i)+\omega(II_i)]=\sum_i \omega(T_i)=1.
$$
Los pares de apariciones usan idénticos triángulos de atajo y de camino, cuyas contribuciones se cancelan en la suma central. Cada camino largo pertenece a una aparición positiva y una negativa. Elegir $N_i$ en el lado positivo lo cubre una vez, al igual que elegir $N_i$ en el negativo. Las dos elecciones globales tienen igual soporte y sus bits difieren en la suma indicada. Con $M\le1822$ apariciones, la construcción de ciclos usa a lo sumo $1260M+4(3M/2)=1266M$ aristas en esta comparación.

Cuando hace falta un conmutador lo colocamos primero y elegimos la reserva $X$ entre las aristas restantes. El lema siguiente transporta el catálogo ordinario al grafo dado. Le añadimos ambos modos del conmutador. Para un resto compatible $R\subseteq X$, el conmutador en el caso de índice uno, o la clase de la base en el caso de índice dos, fija la paridad de las entradas difíciles elegidas.

**Lema 5.1 (colocación simultánea).** Sea $W_0$ el conmutador acotado o el grafo vacío, y sea $X$ disjunto en aristas de $W_0$. Pongamos $D_*=\max\{\Delta(X),\sqrt n\log n\}$. Bajo las cotas cerradas de densidad de (1) y (2), para $\Delta(X)\le p n$ con $p>0$ suficientemente pequeño existe una base ordinaria disjunta de $X\cup W_0$ con un catálogo fijo de triángulos del grafo. Todo $R\subseteq X$ ordinariamente divisible admite, junto con la base, una descomposición del catálogo. Tanto el grado máximo de la unión como el número máximo de entradas que pasan por un vértice son $O(D_*)$. Cada arista pertenece a un número acotado de entradas.

**Demostración.** Aplicamos [2, Teorema 1.7] con $q=3,r=2$, el teorema del omniabsorbedor refinado. Para enteros $q>r\ge1$ existen $C\ge1$ y $\epsilon>0$ tales que un hipergrafo $r$-uniforme $G_0$ con $\delta_{r-1}(G_0)\ge(1-\epsilon)n$ y un subhipergrafo abarcador $X\subseteq G_0$ con $\Delta_{r-1}(X)\le n/C$ admiten un omniabsorbedor $C$-refinado $A_{\rm ord}$ para $K_q^r$ en $G_0$. Su $(r-1)$-grado máximo es a lo sumo $C\max\{\Delta_{r-1}(X),n^{1-1/r}\log n\}$. El refinamiento significa que cada arista de $A_{\rm ord}\cup X$ aparece en a lo sumo $C$ elementos del catálogo [2, Definición 1.6]. Tomamos $G_0=K_n$, de grado mínimo $n-1$.

Sea $D=\max\{1,\Delta(X\cup A_{\rm ord})\}\le(1+C)D_*$. La suma de incidencias del catálogo da a lo sumo $CnD/6$ triángulos. Conservamos las aristas de reserva y sustituimos cada otra arista de la base $uv$ por un camino propio de cuatro aristas $uxyzv$ en $G$ que evita todas las aristas de $X$, de $W_0$ y de los caminos ya instalados. Elegimos primero $y$ y luego $x,z$ en las respectivas vecindades comunes, de tamaño al menos $(1-2d_1)n$. Excluimos las otras raíces y caminos de los a lo sumo $C$ triángulos que contienen $uv$, en total a lo sumo $7C+O(1)$ vértices. Hay a lo sumo $3nD/2$ usos auxiliares. Un tope de $\lceil12D\rceil$ usos por vértice excluye a lo sumo $n/8$ vértices. Por tanto, la unión $U$ de los caminos y $X$ satisface
$$
 \Delta(U)\le D+2\lceil12D\rceil .
$$
Cada triángulo expandido es un ciclo simple de longitud $3,6,9$ o $12$. Cada arista de los caminos corresponde a una sola arista original. La contienen a lo sumo $C$ ciclos, y por cualquier vértice pasan a lo sumo $C\Delta(U)/2$ ciclos.

Para cada ciclo expandido $F$ usamos la siguiente versión del transformador de Lee [3, Sección 4] en grafos ordinarios. Sean $k=|E(F)|$, $M$ una unión de $k/3$ triángulos disjuntos y $S$ una unión de $k$ ciclos de cuatro aristas con un único vértice común, el centro. Todos los vértices auxiliares son nuevos dentro del dispositivo. Para cada lado $Y=F,M$ orientamos sus ciclos. Por cada arista dirigida $uv$ introducimos tres vértices $a,b,c$ y los caminos $uav$ y $ubacv$. Sean $I_Y$ los triángulos $uva$ y $II_Y$ los triángulos $uab,avc$, sobre todas las aristas dirigidas. Cada subdivisión en cuatro aristas se aplica biyectivamente en aristas sobre $S$: los vértices originales van al centro y los tres interiores van en orden a los otros tres vértices de una rama distinta.

En cada componente subdividida, sean $v_i$ los vértices en orden cíclico y $h_i$ sus imágenes. Para cada $i$ elegimos $x_i$ adyacente a $v_{i-1},v_i,h_{i-1},h_i$. En la vecindad común de $v_i,h_i$ elegimos un camino $x_i p_i q_i x_{i+1}$. Cada paso exige adyacencia a lo sumo a cuatro vértices dados. La Tabla 3 da al menos $(1-4d_1)n$ opciones antes de las exclusiones. En las siguientes listas la yuxtaposición denota un triángulo y los índices son cíclicos dentro de cada componente.
$$
\begin{aligned}
 D_i={}&\{v_i v_{i+1}x_{i+1},\ h_i x_i p_i,\ v_i p_i q_i,\ h_i q_i x_{i+1}\},\\
 B_i={}&\{h_i h_{i+1}x_{i+1},\ v_i x_i p_i,\ h_i p_i q_i,\ v_i q_i x_{i+1}\}.
\end{aligned}
$$
Cada arista del camino aparece una vez en cada lista. Los dos triángulos en los extremos del camino usan el mismo centro. El triángulo sobre la arista de la raíz aporta los radios complementarios en el testigo. En efecto, el triángulo de índice $i$ cubre los dos radios en $x_{i+1}$ que dejan los caminos de índices $i$ y $i+1$. Así se intercambia el ciclo subdividido por su imagen en $S$ y se cubren las mismas aristas privadas.

![Figura 2. Un mismo camino en los dos modos. Cada arista del camino queda cubierta por el triángulo del lado indicado. El triángulo restante de cada lista se apoya en la arista saliente de la raíz.](figures/cycle-modes.pdf)

En cada lado definimos $D_Y=I_Y\cup\bigcup_i D_i$ y $B_Y=II_Y\cup\bigcup_i B_i$. Las listas completas son
$$
 \mathcal A_{\rm off}=B_F\cup D_M,\qquad
 \mathcal A_{\rm on}=D_F\cup B_M\cup M .
$$
En el modo inactivo, $B_F$ cubre las ramas y $D_M$ las aristas de los triángulos modelo. En el activo, $D_F$ cubre $F$, $B_M$ cubre las ramas y los triángulos de $M$ cubren sus propias aristas. Para $k=3,6,9,12$, el grafo privado tiene $105k$ aristas y $34k+1$ vértices auxiliares. Las dos listas contienen $35k$ y $35k+k/3$ triángulos. El verificador finito enumera sus ternas etiquetadas y compara las multiplicidades con las del grafo privado, construido independientemente, y las de la raíz.

Limitamos los usos auxiliares a $\lceil BD\rceil$ por vértice, con $B$ constante. Por el conteo de ciclos, a lo sumo $409Cn/(6B)$ vértices alcanzan el tope. Incluyendo $W_0$, el grado máximo utilizado durante la colocación es a lo sumo
$$
 \Delta(W_0)+\Delta(U)+421\big(C\Delta(U)/2+\lceil BD\rceil\big).
$$
En efecto, cada ciclo involucra a lo sumo $409+12$ vértices y cada uso de un vértice se carga a un ciclo raíz o al tope auxiliar. Elegimos primero $B$ y luego $p$ suficientemente pequeño para que los vértices saturados y los vecinos usados quepan en los márgenes lineales. Una arista privada aparece a lo sumo en dos modos de su propio dispositivo. Una arista de $U$ aparece en a lo sumo $C$ plantillas de ciclos, una vez por modo activo. El nuevo catálogo tiene multiplicidad por arista a lo sumo $\max\{2,C\}$. Al activar los modos de una descomposición ordinaria de $A_{\rm ord}\cup R$ se cubren los caminos y $R$ una sola vez por la correspondencia con las aristas originales. Los demás dispositivos quedan inactivos. Esto prueba el lema. $\square$

Colocamos un absorbedor individual en cada entrada fácil del catálogo. Cada entrada difícil recibe un dispositivo de par y un terminal compañero en $D_3\subseteq D_2$. En una descomposición elegida, el dispositivo cubre el terminal exactamente cuando se selecciona su entrada difícil. El número de terminales restantes tiene paridad fija. Añadimos uno si hace falta para que ese número sea par. El Lema 3.2 proporciona los nuevos terminales e interfaces.

Distribuimos los terminales en un número impar $r$ de celdas, permitiendo una celda vacía. Entre celdas consecutivas colocamos un triángulo de interfaz; en cada celda instalamos los absorbedores de sus posibles pares de raíces. Si $s_i$ indica que el terminal $i$ necesita cobertura, ponemos $x_0=1$ y $x_i=s_i+1+x_{i-1}\pmod2$. Entonces $x_r=0$. En la celda $i$ cubrimos el terminal cuando $s_i=1$, la interfaz izquierda cuando $x_{i-1}=0$ y la derecha cuando $x_i=1$. Hay cero o dos raíces por cubrir y cada interfaz interna se cubre una vez. Para seguir el grado, sea $D_0$ el máximo entre uno y el grado máximo del conjunto formado por la base transportada, la reserva y el conmutador. Con multiplicidad por arista $C_0=\max\{C,2\}+2$ hay a lo sumo $C_0nD_0/6$ triángulos del catálogo y a lo sumo $C_0D_0/2$ por vértice. Hay a lo sumo un terminal por entrada, un terminal adicional, una interfaz por par de celdas consecutivas y tres dispositivos de pares por celda. Sea $M_0=C_0nD_0/6$. Hay a lo sumo $10(M_0+3)$ colocaciones, cada una con a lo sumo $126$ usos de vértices nuevos (incluso un dispositivo de 60 aristas tiene a lo sumo 120 extremos). Con tope $\lceil B_0D_0\rceil$, a lo sumo $1260(M_0+3)/(B_0D_0)$ vértices se saturan. Un terminal actúa como raíz en a lo sumo dos pares posteriores y una interfaz en a lo sumo cuatro. Un terminal puede heredar un ancla de su entrada. Cargar estos usos a la raíz original o a la colocación que creó el vértice acota el grado utilizado por
$$
 D_0+5\cdot126\big(C_0D_0/2+\lceil B_0D_0\rceil\big).
$$
Elegimos $B_0$ para que la fracción saturada sea menor que $10^{-9}/4$ y reducimos $p$ hasta que el grado sea menor que $10^{-9}n/2$. Los Lemas 3.1 y 3.2 se aplican en cada paso, también al colocar una interfaz nueva. Obtenemos un absorbedor permitido $A$ de grado máximo $O(\max\{\Delta(X),\sqrt n\log n\})$. Para cada $R\subseteq X$ compatible, incluido $R=\varnothing$, el grafo $A\cup R$ admite descomposición.

## 6. Cómo completar el empaquetamiento

Podemos elegir la reserva con densidad fija pequeña $p$ de manera que $\Delta(X)\le2pn$ y cada $uv\in E$ tenga al menos $K$ extensiones permitidas $uvw$ con $uw,vw\in X$, donde $K$ es un múltiplo positivo fijo de $p^2n$ redondeado hacia abajo. Elegimos las aristas disponibles independientemente con probabilidad $p$. Dos terceros vértices distintos examinan pares disjuntos de aristas. Tras las exclusiones acotadas del conmutador, cada conteo de candidatos tiene media al menos $np^2/2$ y cada grado de reserva tiene media a lo sumo $np$. Para la desviación $np^2/4$ la desigualdad de Hoeffding acota la probabilidad total de fallo por $4n^2\exp(-np^4/8)$. Para $p>0$ fijo esta cota tiende a cero y podemos tomar $K=\lfloor np^2/4\rfloor$.

Al suprimir $A\cup X$, el esqueleto conserva holgura positiva en (2) para $p$ suficientemente pequeño. Aplicamos a sus estrellas la siguiente consecuencia del teorema de emparejamientos ponderados de Ehard, Glock y Joos [5, Teorema 1.2]. El peso de los triángulos incidentes en una estrella de grado $d$ es $d/2$. Podemos elegir la tolerancia para dejar un grafo $P$ de grado máximo $D$ con $64nD\le K^2$.

**Lema de empaquetamiento (tolerancia fija).** Para cada $\eta>0$ fijo y una holgura residual fija, todo complejo residual suficientemente grande admite un empaquetamiento permitido que deja a lo sumo $\eta n$ aristas descubiertas en cada vértice.

**Demostración.** La Proposición 1.2 con la holgura residual $\sigma'>0$ da una ponderación inicial de carga unitaria y peso máximo $C/n$. Fijemos $r=\beta\sigma'/2$ y sumemos cubrimientos unitarios sucesivos, retirando cada cara al alcanzar peso acumulado dos. Tras $j$ rondas la carga total de cada arista es $j$, por lo que se han retirado a lo sumo $j/2$ caras incidentes. Mientras $j\le 2rn$, su eliminación aumenta $d_2$ a lo sumo en $r$ y deja holgura $\sigma'/2$ para el cubrimiento siguiente. Ninguna ronda asigna más de uno a una cara. Promediar $\lfloor 2rn\rfloor+1$ rondas acota cada peso por $3/(2rn)$ y conserva la carga unitaria.

Para deducir la afirmación en un hipergrafo simple, sean $\mu_T\le C/n$ la ponderación inicial difusa de carga unitaria del complejo restante $J$ y $q=\sqrt n$. Conservamos cada cara permitida independientemente con probabilidad $q\mu_T$. Los vértices del hipergrafo de caras conservadas son las aristas del grafo. Cada uno tiene grado esperado $q$ y cada par tiene cogrado a lo sumo uno. El número esperado de caras conservadas que pasan por un vértice $v$ es $q\deg_J(v)/2$, pues cada cara usa dos aristas en $v$. La desigualdad de Chernoff con error relativo $q^{-1/4}$ y la cota de la unión para a lo sumo $n^2+n$ pruebas dan una realización que cumple todas las estimaciones. Sea $\Delta=\lceil(1+q^{-1/4})q\rceil$. En [5, Teorema 1.2] tomamos uniformidad tres, exponente de cogrado $1/2$ y un peso indicador por estrella. Cada estrella tiene masa $\Theta(qn)>\Delta^{3/2}$ y los números de caras y de pruebas son polinomiales en $\Delta$. El teorema selecciona un emparejamiento con $(1+o(1))\deg_J(v)/2$ caras por cada $v$. Deja $o(n)$ aristas en cada vértice, como se requiere para cualquier tolerancia fija. $\square$

El muestreo prueba la existencia del hipergrafo auxiliar y es independiente del proceso ordenado del artículo B.

Procesamos las aristas de $P$ en orden arbitrario, con tope $t_{\rm cap}=\lfloor K/8\rfloor$ para los usos de cada vértice auxiliar. Para $16\le K\le n$, a lo sumo $nD/(2t_{\rm cap})\le K/8$ vértices alcanzan el tope. En cada extremo de la arista siguiente se han usado a lo sumo $D+2t_{\rm cap}$ aristas de reserva. El número de candidatos excluidos es, por tanto, a lo sumo
$$
 K/8+2D+4t_{\rm cap}\le K/8+K/32+K/2=21K/32<K .
$$
**Conclusión de la demostración del Teorema 1.1.** Queda un candidato disponible que cubre la arista usando dos aristas nuevas de $X$. Sea $Y$ el conjunto de aristas de reserva usadas así. Restamos de $\mathbf1_E$ las incidencias del empaquetamiento, los triángulos de cobertura y una descomposición de base de $A$. El resto es exactamente $\mathbf1_{X\setminus Y}$. Si $\mathbf1_E\in L$, el resto pertenece a $L$ y el absorbedor descompone $A\cup(X\setminus Y)$. Estas caras forman una partición de $E$. Recíprocamente, al sumar las columnas de cualquier descomposición permitida resulta $\mathbf1_E\in L$. $\square$

**Lema 6.1 (reserva a escala de potencia).** Fijemos $0<\zeta<1/4$. Supongamos que $d_1,d_2\ge0$ satisfacen (1) y (2) con $\sigma=0$. Entonces existen $U_\zeta,N_\zeta$ tales que todo complejo de orden $n\ge N_\zeta$ que satisface estas hipótesis admite conjuntos disjuntos de aristas $X,A$ con las siguientes propiedades.
$$
 \Delta(X\cup A)\le U_\zeta n^{1-\zeta},\qquad
 |\{w\in E_{uv}:uw,vw\in X\}|\ge n^{1-2\zeta}/4\quad(uv\in E).
$$
Para todo $R\subseteq X$ con $\mathbf1_R\in L$ existe una descomposición permitida de $A\cup R$.

**Demostración.** Colocamos primero el conmutador acotado. Muestreamos las aristas disponibles con probabilidad $p=n^{-\zeta}$. Para cada arista al menos $(11/20)n-O(1)$ terceros vértices permitidos evitan el conmutador. Terceros vértices distintos examinan pares disjuntos de aristas, de modo que el número esperado de candidatos es al menos $(n/2)p^2$ para $n$ suficientemente grande. Una desviación $np^2/4$ aún deja el número requerido. Los grados tienen medias a lo sumo $np$. Para a lo sumo $n$ indicadores independientes, Hoeffding da una cola unilateral a lo sumo $\exp(-2(np^2/4)^2/n)$ para la desviación $np^2/4$. Las pruebas de grado admiten una desviación aún mayor. La probabilidad de fallo entre todas las pruebas de grado y extensión es a lo sumo $4n^2\exp(-n^{1-4\zeta}/8)$ para $n$ grande y tiende a cero. Fijemos un resultado con $\Delta(X)\le2np$. La Sección 5 instala $A$ y cubre todo $R$ compatible. Como $\sqrt n\log n=O(n^{1-\zeta})$, su cota de grado da la primera estimación. $\square$

El artículo B aplica este lema antes de iniciar el empaquetamiento aleatorio.

## 7. Un complejo donde se manifiesta el bit adicional

Damos la versión con esqueleto mixto del ejemplo de cuatro colores de Lee [3, 4]. Fijemos $t\ge33$ impar y tomemos el esqueleto completo $t$-partito con partes de tamaño $M=24k+3$. En cada parte asignamos $6k$ vértices a cada uno de los cuatro colores $0,1,2,3$. Los tres restantes reciben el color $1$ en la primera parte, $2$ en la segunda y $3$ en las demás. Prohibimos exactamente los triángulos del grafo con patrones de colores no ordenados $000,011,022,033,123$.

Cada arista tiene exactamente un color prohibido para su tercer vértice, que debe pertenecer a una de las otras $t-2$ partes. Con $n=tM$ podemos tomar
$$
 d_1=1/t,\qquad d_2=(t-2)(6k+3)/(tM).
$$
El miembro izquierdo de (2) tiende a $(125+387/t)/137<1$ cuando $k$ tiende a infinito. Además, cada grado es $(t-1)M$, que es par, y el total de aristas es $\binom t2 M^2$, divisible por tres. Por tanto, $\mathbf1_E\in B$.

Asignamos peso $2$ a una arista con ambos extremos de color cero o con dos colores no nulos distintos, peso $-1$ a una arista con un solo extremo cero y peso cero a una arista con dos colores no nulos iguales. Cada cara permitida tiene peso total cero módulo cuatro: dos ceros aportan $2-1-1$, un cero aporta $-1-1+2$ y una cara permitida sin ceros tiene cero o dos aristas entre colores distintos. Para evaluar todo el grafo, una clique con cantidades de colores $a_0,a_1,a_2,a_3$ y orden $m$ tiene peso
$$
 2\binom{a_0}{2}-a_0(m-a_0)+2\sum_{1\le i<j\le3}a_i a_j
 =a_0(2a_0-m-1)+2\sum_{1\le i<j\le3}a_i a_j .
$$
En la clique completa $m=n$ es impar, $a_0$ es par y las tres cantidades de colores no nulos son impares. El valor es dos módulo cuatro. Dentro de cada parte eliminada el orden vuelve a ser impar, pero solo una cantidad no nula es impar, lo que da cero módulo cuatro. Restando los pesos de las partes queda dos en $E$. Así, $\mathbf1_E\notin L$ y el cociente del Teorema 1.1 tiene orden exactamente dos en esta familia.

Para $t=35$, sustituir la cota indicada de $d_2$ da holgura $-22/196595$ en $k=46$ y $66/1807715$ en $k=47$. Crece hasta $33/4795$, aproximadamente $0.00688$. La holgura límite y la del primer entero con holgura positiva difieren sustancialmente. Para cada $t\ge33$ impar, los déficits indicados dan holgura positiva exactamente cuando $(288t-9288)k>1089(t-1)$. El menor entero $k$ para estas cotas es, pues, $\lfloor1089(t-1)/(288t-9288)\rfloor+1$. En $t=33$ vale $162$. Para el teorema asintótico tomamos además $n$ suficientemente grande a holgura fija.

## 8. El corte de vértices y el efecto de suprimir caras

**Teorema 8.1.** Bajo las hipótesis del Teorema 1.1 supongamos $[B:L]=2$. Existe una bipartición no trivial, sin orden entre sus partes, de $V$ tal que los coeficientes impares de todo representante de (3) corresponden exactamente a sus aristas de cruce. Sean $t(v)\in\mathbb F_2$ el lado de $v$ y $\chi:B\to\mathbb F_2$ la aplicación al cociente. Para cada triángulo ordinario $abc$ elijamos $d$ tal que $abd,acd,bcd$ sean caras permitidas. Tal elección existe y
$$
 \chi(c(abc))=t(a)+t(b)+t(c)+t(d).
$$

**Demostración.** Sea $w_{uv}$ el coeficiente de $uv$ en un representante $\ell$ y pongamos $q_{uv}=w_{uv}\bmod 2$. La columna de un triángulo ordinario pertenece a $B$, de modo que sus tres valores de $q$ suman cero. Fijemos la raíz $r$. Para etiquetar $v$ elegimos un vecino común $x$ de $v,r$ y ponemos $t(v)=q_{vx}-q_{rx}$. Para comparar dos elecciones $x,y$ tomamos un vecino común $z$ de $v,r,x,y$. Por la Tabla 3 hay al menos $(1-4d_1)n>0$ elecciones. Aplicando dos veces la ecuación triangular obtenemos
$$
 q_{vx}-q_{rx}
 =(q_{vz}-q_{xz})-(q_{rz}-q_{xz})
 =q_{vz}-q_{rz}.
$$
El mismo cálculo para $y$ prueba la independencia de la elección. Para $u,v$ adyacentes evaluamos las dos etiquetas a través de un vecino común de $r,u,v$. Entonces $q_{uv}=t(u)-t(v)$.

Dos representantes coinciden sobre $B$, donde ambos son $2\chi$. Seis veces el vector unitario de cualquier arista pertenece a $B$. Así, $6(w_e-w'_e)=0\bmod4$ y ambos representantes dan el mismo $q_e$. Dos etiquetados con las mismas diferencias en las aristas difieren en una constante, pues el grafo es conexo. Esto prueba la unicidad salvo intercambio de lados y la invariancia bajo automorfismos del complejo.

Para leer el carácter exigimos primero que $d$ sea adyacente a $a,b,c$ y luego excluimos las caras ausentes que pasan por $ab,ac,bc$. Quedan al menos $(1-3d_1-3d_2)n$ elecciones y $d_1+d_2\le137/500<1/3$. Sumamos los pesos de las cuatro caras sobre $abcd$. Cada arista aparece dos veces y tres pesos son cero módulo cuatro, de modo que
$$
 \begin{aligned}
 2\chi(c(abc))&=2\sum_{e\subset abcd}w_e\\
              &=2\big(t(a)+t(b)+t(c)+t(d)\big)\pmod4 .
 \end{aligned}
$$
En la segunda línea la etiqueta de cada vértice aparece en tres aristas incidentes. Dividir por dos da la igualdad en $\mathbb F_2$. Si todas las etiquetas coincidieran, la igualdad anularía $\chi$ sobre las columnas de todos los triángulos ordinarios. Estas generan $B$ por la Sección 4. Por tanto, aparecen ambos lados. $\square$

También podemos reconstruir el corte directamente de la cuarta capa difícil. Sea $\omega(abc)=\mathbf1_{D_4}(abc)$, que coincide con $\chi(c(abc))$ por la Sección 4. Dados $u,v$, elegimos un triángulo $abc$ en su vecindad común mediante pruebas sucesivas de dos, tres y cuatro adyacencias. Al sumar los cuatro bits de las caras de cada uno de $uabc,vabc$ se obtiene la suma de las cuatro etiquetas módulo dos. Al sumar las dos igualdades se cancelan el triángulo de la base y sus tres etiquetas. Luego
$$
 t(u)+t(v)=\omega(uab)+\omega(uac)+\omega(ubc)+\omega(vab)+\omega(vac)+\omega(vbc).
$$
Los seis bits determinan la diferencia de las etiquetas incluso para vértices no adyacentes. Fijar una etiqueta determina así el corte canónico salvo traslación en $\mathbb F_2$. En el ejemplo de la Sección 7 los lados son el color cero y los tres colores no nulos. Los patrones $111$ y $123$ tienen idénticas etiquetas en sus tres vértices y bits diferentes. El vértice de relleno explica la diferencia.

**Corolario 8.2.** Sea $F$ una familia de caras permitidas con a lo sumo $\beta\sigma n/2$ miembros por arista del grafo. Para todo $n$ suficientemente grande se cumple lo siguiente. En el caso de índice dos, prohibir $F$ conserva el retículo permitido y su corte. En todo complejo compatible alguna descomposición usa a lo sumo un elemento de $F$.

**Demostración.** El esqueleto permanece fijo. Prohibir $F$ aumenta $d_2$ a lo sumo en $\beta\sigma/2$ y deja holgura al menos $\sigma/2$. Sea $L_0$ el retículo permitido restante. El Teorema 1.1 da $[B:L_0]\le2$. Si $[B:L]=2$, la identidad $[B:L_0]=[B:L][L:L_0]$ obliga a que $L=L_0$. Por (3) este retículo determina el corte.

Supongamos ahora $\mathbf1_E\in L$. Si $\mathbf1_E\in L_0$, el Teorema 1.1 da una descomposición que evita $F$. En otro caso $\mathbf1_E$ representa la única clase no nula de $B/L_0$. Algún $T\in F$ representa esta clase, pues todas las columnas permitidas juntas generan $L$. Reincorporamos solo $T$. La relación $\mathbf1_E-c(T)\in L_0$ hace compatible el complejo restaurado y toda descomposición en él debe usar $T$. Recíprocamente, una descomposición que corta $F$ solo en $T$ da esta relación al retirar $T$. El cociente identifica así todos los posibles casos de intersección única. $\square$

A lo sumo una cara puede pertenecer a todas las descomposiciones de un complejo compatible: dos contradirían el corolario aplicado al par. El ejemplo de la Sección 7 alcanza uno. Añadimos un triángulo $T$ antes prohibido de patrón $123$. Su peso es dos módulo cuatro, igual que el de $\mathbf1_E$. El complejo ampliado es compatible y se descompone. Toda descomposición usa $T$ porque el complejo original no tenía ninguna.

### 8.1. Restricción del esqueleto

El carácter también persiste al eliminar aristas si el complejo residual conserva holgura positiva. Sea $G'$ un subgrafo abarcador de $G$ y conservemos una familia cualquiera de las caras originales soportadas en $G'$. Sea $L'$ el retículo permitido en $G'$. Extendemos por cero los vectores de $E(G')$ en las aristas eliminadas.

**Proposición 8.3.** Supongamos $[B:L]=2$ y sea $\ell$ un carácter de (3). Si el complejo restringido tiene holgura positiva fija en (2), entonces, para $n$ suficientemente grande, su retículo permitido es
$$
 L'=\{f\in B(G'):\ell(f)=0\},\qquad [B(G'):L']=2 .
$$
Su corte no ordenado coincide con el del complejo original.

**Demostración.** Por el Teorema 8.1 existe una arista original $uv$ de coeficiente impar. Supongamos pares todos los coeficientes de las aristas conservadas. El grado mínimo de $G'$ supera $n/2$, por lo que $u,v$ tienen un vecino común $z$ en $G'$. El triángulo original $uvz$ pertenece a $B$ y su carácter debe ser par. Sin embargo, sus dos coeficientes conservados son pares y el de $uv$ es impar. Por tanto, alguna arista conservada $e$ tiene coeficiente impar.

El vector $6u_e$ pertenece a $B(G')$ por las dos condiciones de divisibilidad ordinaria y $\ell(6u_e)=2$. La restricción de $\ell$ a $B(G')$ tiene, pues, núcleo de índice dos. Toda cara conservada pertenece a ese núcleo. El Teorema 1.1 acota el índice de $L'$ por dos y fuerza la igualdad con el núcleo. Las etiquetas del Teorema 8.1 siguen dando las mismas paridades en las aristas conservadas. Como $G'$ es conexo, determinan el mismo corte no ordenado. $\square$

La Proposición 8.3 da un criterio de completación respecto del retículo original. Partimos de una base de índice dos $(G,H_0)$ y admitimos nuevas caras para formar $H^+\supseteq H_0$. Llamamos impar a una cara si $\ell(c(T))=2$. Sea $P$ un empaquetamiento disjunto en aristas en $H^+$ y sea $E_P$ la unión de sus aristas. Supongamos $\mathbf1_E\in B(G)$ y $\Delta(E_P)\le\alpha\sigma n/2$. Retirar $E_P$ cuesta a lo sumo $\sigma/2$ en déficit de grado normalizado y solo puede reducir las caras ausentes entre los vecinos comunes conservados. La Proposición 8.3 se aplica a las caras restantes de la base.

En estas condiciones $P$ se extiende si y solo si
$$
 \ell(\mathbf1_E)=\sum_{T\in P}\ell(c(T))
 \quad\text{o sobrevive una cara impar de }H^+\text{}.
$$
En efecto, el indicador residual es $\mathbf1_E-\sum_{T\in P}c(T)$ y satisface la divisibilidad ordinaria en el esqueleto restante. Si su valor es cero, pertenece al retículo de la base restante y el Teorema 1.1 da una completación con caras de la base. Si su valor es dos y sobrevive una cara impar $S$, al restar $c(S)$ se obtiene un vector del retículo de la base restante. Reincorporar $S$ hace compatible el resto. El Teorema 1.1 da una completación en la que $S$ es la única cara adicional exterior a la base. Con valor dos y sin cara impar restante, el indicador residual no puede ser suma de columnas permitidas.

La extensibilidad individual no implica extensibilidad conjunta. Añadamos al complejo de la Sección 7 solo dos caras $123$ antes prohibidas y disjuntas en vértices. El objetivo original y las dos caras nuevas valen dos. Cada cara nueva aparece en alguna descomposición, pues añadirla sola hace compatible el complejo. Prescribir ambas deja valor dos sin ninguna cara impar restante. No admiten, por tanto, una completación conjunta, aunque la unión tenga grado máximo dos.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) ayudó en el desarrollo en Lean, la revisión de las constantes y la preparación del manuscrito. Lean y mathlib se utilizaron para comprobar los enunciados formales identificados en el suplemento común. El autor es responsable de los argumentos, las citas, el código y la presentación.

## Referencias

[1] M. Delcourt, T. Lesgourgues and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[2] M. Delcourt and L. Postle. *Refined absorption: a new proof of the existence conjecture*. arXiv:2402.17855 (2024). <https://arxiv.org/abs/2402.17855>

[3] H. Lee. *Towards a high-dimensional Dirac's theorem*. arXiv:2310.15909v2 (2025). <https://arxiv.org/abs/2310.15909v2>

[4] J. P. Traverso Gianini. *Triangle decompositions in dense simplicial complexes: a shared Lean companion*. Supplement to Papers A and B, preprint 1.0 (2026). See the source catalog and the entries on refined absorption and fixed-tolerance packing.


[5] S. Ehard, S. Glock and F. Joos. *Pseudorandom hypergraph matchings*. Combinatorics, Probability and Computing 29 (2020), 868–885. <https://arxiv.org/abs/1907.09946>

[6] M. Delcourt and L. Postle. *A proof of Nash-Williams' conjecture*. arXiv:2606.11178v1 (2026). <https://arxiv.org/abs/2606.11178v1>

[7] P. Keevash. *The existence of designs II*. arXiv:1802.05900 (2018). <https://arxiv.org/abs/1802.05900>

[8] S. Glock, D. Kühn, A. Lo and D. Osthus. *The existence of designs via iterative absorption: hypergraph $F$-designs for arbitrary $F$*. Memoirs of the American Mathematical Society 284 (2023), no. 1406. <https://arxiv.org/abs/1611.06827v3>

[9] J. P. Traverso Gianini. *Triangle decompositions III: Physical typed absorption and prescribed statistics*. aiXiv:2611.00018 (2026). <https://aixiv.online/pdf/2611.00018>

[10] R. M. Wilson. *A diagonal form for the incidence matrices of $t$-subsets vs. $k$-subsets*. European Journal of Combinatorics 11 (1990), 609–615. <https://doi.org/10.1016/S0195-6698(13)80046-7>



[11] J. P. Traverso Gianini. *Maximum-entropy enumeration of triangle decompositions in dense simplicial complexes*. Paper B, preprint 1.0 (2026). DOI 10.5281/zenodo.24611007.
