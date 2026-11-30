import OddValuation17.Certificate147

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1184 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 251 D) D)) (E (J 255 D) D)) D) D) (E (J 261 D) D)) D) (E (J 267 D) D)) (E (J 269 D) D)) D) (E (J 275 D) D)) D) D) D) D) D) (E (J 295 D) D)) D) D) D) D) D) (E (J 323 D) D)) (E (J 329 D) D)) D) (E (J 341 D) D)) (E (J 347 D) D)) D) D) D) D) (E (J 385 D) D)) (E (J 395 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 469 D) D)) D) (E (J 503 D) D)) D) D) (E (J 569 D) D)) D) D) (E (J 665 D) D)) (E (J 707 D) D)) D) D) D) D) (E (J 1069 D) D)) (E (J 1203 D) D)) D) D) (E (J 2005 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1184 : (State.search 480155 635040 131 2).Closed :=
  checkCertificate_sound cert_chunk1184 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1185 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 167 D) D)) D) D) (E (J 175 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 181 D) D)) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) D) D) (E (J 235 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1185 : (State.search 5135 6720 137 3).Closed :=
  checkCertificate_sound cert_chunk1185 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1186 : Certificate := (P (P (P (P (P (P (S (State.search 5135 6720 137 3) chunk1185) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) D) D) (E (J 255 D) D)) (E (J 263 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 205 D) D)) D) (E (J 211 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 281 D) D)) D) D) (E (J 309 D) D)) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1186 : (State.search 5135 6720 125 3).Closed :=
  checkCertificate_sound cert_chunk1186 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1187 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 5135 6720 125 3) chunk1186) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 205 D) D)) (E (J 207 D) D)) D) (E (J 213 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) (E (J 243 D) D)) D) D) (E (J 257 D) D)) D) (E (J 267 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 307 D) D)) (E (J 315 D) D)) D) D) D) D) (E (J 371 D) D)) (E (J 385 D) D)) D) D) (E (J 443 D) D)) D) (E (J 495 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 221 D) D)) (E (J 223 D) D)) D) (E (J 229 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 279 D) D)) D) (E (J 291 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 421 D) D)) (E (J 441 D) D)) D) D) (E (J 515 D) D)) D) (E (J 589 D) D)) D) D) D) D) D) D) (E (J 1369 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1187 : (State.search 5135 6720 109 3).Closed :=
  checkCertificate_sound cert_chunk1187 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1188 : Certificate := (P (P (P (S (State.search 5135 6720 109 3) chunk1187) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 215 D) D)) D) D) D) D) D) (E (J 229 D) D)) (E (J 231 D) D)) D) (E (J 237 D) D)) (E (J 241 D) D)) D) D) D) D) (E (J 259 D) D)) (E (J 263 D) D)) D) D) (E (J 277 D) D)) D) D) (E (J 293 D) D)) D) (E (J 307 D) D)) D) D) (E (J 331 D) D)) D) D) (E (J 361 D) D)) (E (J 373 D) D)) D) D) D) D) (E (J 453 D) D)) (E (J 477 D) D)) D) D) (E (J 565 D) D)) D) (E (J 653 D) D)) D) D) D) D) D) D) (E (J 1783 D) D)) D) (E (J 4185 D) D)) D)) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 233 D) D)) D) D) D) D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) (E (J 259 D) D)) (E (J 263 D) D)) D) D) D) D) (E (J 285 D) D)) (E (J 291 D) D)) D) D) (E (J 307 D) D)) D) D) (E (J 329 D) D)) D) (E (J 345 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 415 D) D)) (E (J 429 D) D)) D) D) D) D) (E (J 541 D) D)) (E (J 575 D) D)) D) D) (E (J 711 D) D)) D) (E (J 855 D) D)) D) D) D) D) D) D) (E (J 4969 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1188 : (State.search 5135 6720 103 3).Closed :=
  checkCertificate_sound cert_chunk1188 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1189 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 241 D) D)) D) (E (J 245 D) D)) (E (J 249 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 271 D) D)) D) D) D) D) D) (E (J 293 D) D)) (E (J 297 D) D)) D) (E (J 307 D) D)) (E (J 313 D) D)) D) D) D) D) (E (J 343 D) D)) (E (J 351 D) D)) D) D) (E (J 377 D) D)) D) D) (E (J 409 D) D)) D) (E (J 435 D) D)) D) D) (E (J 483 D) D)) D) D) (E (J 549 D) D)) (E (J 579 D) D)) D) D) D) D) (E (J 801 D) D)) (E (J 873 D) D)) D) D) (E (J 1231 D) D)) D) (E (J 1741 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1189 : (State.search 498095 658560 123 2).Closed :=
  checkCertificate_sound cert_chunk1189 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1190 : Certificate := (P (P (P (S (State.search 5135 6720 103 3) chunk1188) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 229 D) D)) D) D) D) D) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 263 D) D)) (E (J 265 D) D)) D) (E (J 273 D) D)) (E (J 277 D) D)) D) D) D) D) (E (J 301 D) D)) (E (J 307 D) D)) D) D) (E (J 327 D) D)) D) D) (E (J 351 D) D)) D) (E (J 369 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 449 D) D)) (E (J 469 D) D)) D) D) D) D) (E (J 605 D) D)) (E (J 645 D) D)) D) D) (E (J 821 D) D)) D) (E (J 1021 D) D)) D) D) D) D) D) D) (E (J 92225 D) D))) D)) D) (E (J 117 (P (P (S (State.search 498095 658560 123 2) chunk1189) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1190 : (State.search 5135 6720 97 3).Closed :=
  checkCertificate_sound cert_chunk1190 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1191 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 283 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 301 D) D)) D) D) (E (J 311 D) D)) D) (E (J 317 D) D)) (E (J 321 D) D)) D) (E (J 329 D) D)) D) D) D) D) D) (E (J 361 D) D)) D) D) D) D) D) (E (J 401 D) D)) (E (J 409 D) D)) D) (E (J 429 D) D)) (E (J 439 D) D)) D) D) D) D) (E (J 501 D) D)) (E (J 517 D) D)) D) D) (E (J 575 D) D)) D) D) (E (J 653 D) D)) D) (E (J 721 D) D)) D) D) (E (J 869 D) D)) D) D) (E (J 1111 D) D)) (E (J 1231 D) D)) D) D) D) D) (E (J 3011 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1191 : (State.search 457015 604800 139 2).Closed :=
  checkCertificate_sound cert_chunk1191 _ (by decide +kernel)

end OddValuation17
