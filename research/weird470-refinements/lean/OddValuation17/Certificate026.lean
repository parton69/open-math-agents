import OddValuation17.Certificate025

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk208 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) (E (J 119 D) D))) D) (E (J 123 D) (E (J 123 D) D))) (E (J 125 D) (E (J 127 D) D))) D) (E (J 131 D) (E (J 133 D) D))) (E (J 135 D) (E (J 137 D) D))) D) (E (J 143 D) (E (J 145 D) D))) D) D) D) (E (J 163 D) (E (J 167 D) D))) D) D) (E (J 189 D) (E (J 193 D) D))) D) (E (J 213 D) (E (J 221 D) D))) D) D) (E (J 273 D) (E (J 287 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk208 : (State.power 65 84 71 1 2).Closed :=
  checkCertificate_sound cert_chunk208 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk209 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) (E (J 131 D) D))) D) (E (J 137 D) (E (J 137 D) D))) (E (J 139 D) (E (J 141 D) D))) D) (E (J 147 D) (E (J 149 D) D))) (E (J 151 D) (E (J 153 D) D))) D) (E (J 161 D) (E (J 165 D) D))) D) D) D) (E (J 189 D) (E (J 195 D) D))) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 259 D) (E (J 269 D) D))) D) D) (E (J 353 D) (E (J 377 D) D))) (E (J 407 D) (E (J 443 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 447 D) D)) D) (E (P (P D (E (J 449 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk209 : (State.power 65 84 67 1 2).Closed :=
  checkCertificate_sound cert_chunk209 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk210 : Certificate := (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) (E (J 135 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) D) D) D) D) (E (J 161 D) (E (J 163 D) D))) D) (E (J 171 D) (E (J 173 D) D))) (E (J 175 D) (E (J 177 D) D))) D) (E (J 187 D) (E (J 191 D) D))) (E (J 195 D) (E (J 197 D) D))) D) (E (J 211 D) (E (J 215 D) D))) D) D) D) (E (J 261 D) (E (J 271 D) D))) D) D) (E (J 331 D) (E (J 347 D) D))) D) (E (J 413 D) (E (J 443 D) D))) D) D) (E (J 721 D) (E (J 831 D) D))) (E (J 993 D) (E (J 1233 D) (E (J 1237 D) D)))) D) (E (J 5651 D) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 183 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 223 D) D)) D) D) D) (E (J 281 D) D)) D) D) (E (J 363 D) D)) D) (E (J 465 D) D)) D) D) (E (J 891 D) (E (J 1067 D) D))) (E (J 1349 D) (E (J 1831 D) D))) D)) (E (J 67 (P (P (P (P (P (P D (E (J 465 D) D)) D) D) (E (J 895 D) D)) (E (J 1357 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk210 : (State.power 65 84 61 1 2).Closed :=
  checkCertificate_sound cert_chunk210 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk211 : Certificate := (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) (E (J 139 D) D))) D) D) (E (J 145 D) (E (J 147 D) D))) D) (E (J 151 D) (E (J 153 D) D))) D) D) D) D) D) D) (E (J 177 D) (E (J 179 D) D))) D) (E (J 187 D) (E (J 191 D) D))) (E (J 193 D) (E (J 197 D) D))) D) (E (J 209 D) (E (J 213 D) D))) (E (J 217 D) (E (J 221 D) D))) D) (E (J 239 D) (E (J 245 D) D))) D) D) D) (E (J 305 D) (E (J 317 D) D))) D) D) (E (J 405 D) (E (J 429 D) D))) D) (E (J 535 D) (E (J 585 D) D))) D) D) (E (J 1191 D) (E (J 1527 D) D))) (E (J 2177 D) (E (J 3793 D) (E (J 3833 D) D)))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) (E (J 333 D) D)) D) D) (E (J 457 D) D)) D) (E (J 631 D) D)) D) D) (E (J 1793 D) (E (J 2685 D) D))) (E (J 5657 D) D))) (E (J 69 (P (P (P (P (P (P D D) (E (J 633 D) D)) D) D) (E (J 1809 D) D)) (E (J 5815 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk211 : (State.power 65 84 59 1 2).Closed :=
  checkCertificate_sound cert_chunk211 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk212 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (S (State.search 65 84 79 3) chunk207) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) (E (J 119 D) D))) (E (J 119 D) (E (J 121 D) D))) D) (E (J 125 D) (E (J 127 D) D))) (E (J 127 D) (E (J 129 D) D))) D) (E (J 135 D) (E (J 137 D) D))) D) D) D) (E (J 153 D) (E (J 157 D) D))) D) D) (E (J 175 D) (E (J 181 D) D))) D) (E (J 197 D) (E (J 203 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 205 D) D)) D) D) D))) (S (State.power 65 84 71 1 2) chunk208)) D) (S (State.power 65 84 67 1 2) chunk209)) D) D) (S (State.power 65 84 61 1 2) chunk210)) (S (State.power 65 84 59 1 2) chunk211)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk212 : (State.search 65 84 57 3).Closed :=
  checkCertificate_sound cert_chunk212 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk213 : Certificate := (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) (E (J 161 D) D))) D) D) (E (J 167 D) (E (J 169 D) D))) (E (J 169 D) (E (J 171 D) D))) D) D) D) D) (E (J 185 D) (E (J 187 D) D))) (E (J 189 D) (E (J 191 D) D))) D) D) (E (J 201 D) (E (J 203 D) D))) D) (E (J 211 D) (E (J 215 D) D))) D) D) D) D) D) D) (E (J 267 D) (E (J 271 D) D))) D) (E (J 291 D) (E (J 299 D) D))) (E (J 307 D) (E (J 315 D) D))) D) (E (J 345 D) (E (J 355 D) D))) (E (J 369 D) (E (J 383 D) D))) D) (E (J 433 D) (E (J 455 D) D))) D) D) D) (E (J 721 D) (E (J 791 D) D))) D) D) (E (J 1711 D) (E (J 2269 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 171 D) D)) D) D) (E (J 177 D) D)) (E (J 181 D) D)) D) D) D) D) (E (J 197 D) D)) (E (J 201 D) D)) D) D) (E (J 217 D) D)) D) (E (J 229 D) D)) D) D) D) D) D) D) (E (J 293 D) D)) D) (E (J 325 D) D)) (E (J 343 D) D)) D) (E (J 391 D) D)) (E (J 423 D) D)) D) (E (J 511 D) D)) D) D) D) (E (J 963 D) D)) D) D) (E (J 4257 D) D))) (E (J 81 (P (P (P (P (P D D) (E (J 969 D) D)) D) D) (E (J 4379 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk213 : (State.power 65 84 53 1 2).Closed :=
  checkCertificate_sound cert_chunk213 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk214 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) (E (J 199 D) D))) (E (J 201 D) (E (J 201 D) D))) D) D) D) D) (E (J 213 D) (E (J 215 D) D))) (E (J 215 D) (E (J 217 D) D))) D) D) (E (J 225 D) (E (J 227 D) D))) D) D) (E (J 235 D) (E (J 237 D) D))) D) (E (J 245 D) (E (J 247 D) D))) D) D) (E (J 259 D) (E (J 261 D) D))) D) D) (E (J 277 D) (E (J 281 D) D))) (E (J 285 D) (E (J 289 D) D))) D) D) D) D) (E (J 329 D) (E (J 335 D) D))) (E (J 341 D) (E (J 347 D) D))) D) D) (E (J 385 D) (E (J 393 D) D))) D) (E (J 423 D) (E (J 435 D) D))) D) D) D) D) D) D) (E (J 719 D) (E (J 763 D) D))) D) (E (J 937 D) (E (J 1017 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk214 : (State.search 3055 4032 109 2).Closed :=
  checkCertificate_sound cert_chunk214 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk215 : Certificate := (E (J 97 (P (P (P (P (P (S (State.search 3055 4032 109 2) chunk214) (E (J 1115 D) (E (J 1233 D) D))) D) (E (J 1861 D) (E (J 2253 D) D))) (E (J 2883 D) (E (J 4003 D) D))) D)) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 211 D) D)) (E (J 213 D) D)) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 263 D) D)) D) (E (J 275 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 317 D) D)) (E (J 325 D) D)) D) D) D) D) (E (J 385 D) D)) (E (J 403 D) D)) D) D) (E (J 465 D) D)) D) (E (J 523 D) D)) D) D) D) D) D) D) (E (J 1057 D) D)) D) (E (J 1603 D) D)) (E (J 2205 D) D)) D) (E (J 10631 D) D))) (E (J 101 (P D (E (J 11815 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk215 : (State.power 65 84 47 1 2).Closed :=
  checkCertificate_sound cert_chunk215 _ (by decide +kernel)

end OddValuation17
