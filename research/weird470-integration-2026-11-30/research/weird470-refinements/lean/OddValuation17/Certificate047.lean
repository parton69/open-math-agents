import OddValuation17.Certificate046

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk376 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 175 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 187 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) D) D) (E (J 181 D) D)) D) (E (J 185 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 205 D) D)) (E (J 209 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) D) D) (E (J 237 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk376 : (State.search 9025 11811 137 3).Closed :=
  checkCertificate_sound cert_chunk376 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk377 : Certificate := (P (P (P (P (P (P (S (State.search 9025 11811 137 3) chunk376) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) (E (J 191 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) D) (E (J 213 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 237 D) D)) (E (J 243 D) D)) D) D) D) D) (E (J 275 D) D)) (E (J 283 D) D)) D) D) (E (J 311 D) D)) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk377 : (State.search 9025 11811 125 3).Closed :=
  checkCertificate_sound cert_chunk377 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk378 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 9025 11811 125 3) chunk377) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 231 D) D)) (E (J 233 D) D)) D) D) (E (J 245 D) D)) D) D) (E (J 257 D) D)) D) (E (J 269 D) D)) D) D) (E (J 287 D) D)) D) D) (E (J 309 D) D)) (E (J 317 D) D)) D) D) D) D) (E (J 375 D) D)) (E (J 389 D) D)) D) D) (E (J 447 D) D)) D) (E (J 501 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 225 D) D)) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 281 D) D)) D) (E (J 293 D) D)) D) D) (E (J 315 D) D)) D) D) (E (J 343 D) D)) (E (J 353 D) D)) D) D) D) D) (E (J 425 D) D)) (E (J 445 D) D)) D) D) (E (J 523 D) D)) D) (E (J 597 D) D)) D) D) D) D) D) D) (E (J 1415 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk378 : (State.search 9025 11811 109 3).Closed :=
  checkCertificate_sound cert_chunk378 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk379 : Certificate := (P (P (P (S (State.search 9025 11811 109 3) chunk378) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) D) (E (J 239 D) D)) (E (J 241 D) D)) D) D) D) D) (E (J 261 D) D)) (E (J 265 D) D)) D) D) (E (J 279 D) D)) D) D) (E (J 295 D) D)) D) (E (J 309 D) D)) D) D) (E (J 333 D) D)) D) D) (E (J 363 D) D)) (E (J 375 D) D)) D) D) D) D) (E (J 459 D) D)) (E (J 481 D) D)) D) D) (E (J 573 D) D)) D) (E (J 665 D) D)) D) D) D) D) D) D) (E (J 1865 D) D)) D) (E (J 4663 D) D)) D)) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 251 D) D)) (E (J 255 D) D)) D) (E (J 261 D) D)) (E (J 265 D) D)) D) D) D) D) (E (J 287 D) D)) (E (J 293 D) D)) D) D) (E (J 309 D) D)) D) D) (E (J 331 D) D)) D) (E (J 347 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 419 D) D)) (E (J 435 D) D)) D) D) D) D) (E (J 549 D) D)) (E (J 583 D) D)) D) D) (E (J 723 D) D)) D) (E (J 873 D) D)) D) D) D) D) D) D) (E (J 5657 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk379 : (State.search 9025 11811 103 3).Closed :=
  checkCertificate_sound cert_chunk379 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk380 : Certificate := (P (P (P (S (State.search 9025 11811 103 3) chunk379) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 263 D) D)) (E (J 267 D) D)) D) (E (J 275 D) D)) (E (J 279 D) D)) D) D) D) D) (E (J 303 D) D)) (E (J 309 D) D)) D) D) (E (J 329 D) D)) D) D) (E (J 353 D) D)) D) (E (J 373 D) D)) D) D) (E (J 409 D) D)) D) D) (E (J 455 D) D)) (E (J 473 D) D)) D) D) D) D) (E (J 613 D) D)) (E (J 655 D) D)) D) D) (E (J 839 D) D)) D) (E (J 1047 D) D)) D) D) D) D) D) D)) D)) D) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 295 D) D)) (E (J 299 D) D)) D) (E (J 309 D) D)) (E (J 315 D) D)) D) D) D) D) (E (J 347 D) D)) (E (J 353 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 413 D) D)) D) (E (J 439 D) D)) D) D) (E (J 489 D) D)) D) D) (E (J 557 D) D)) (E (J 587 D) D)) D) D) D) D) (E (J 817 D) D)) (E (J 893 D) D)) D) D) (E (J 1269 D) D)) D) (E (J 1819 D) D)) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk380 : (State.search 9025 11811 97 3).Closed :=
  checkCertificate_sound cert_chunk380 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk381 : Certificate := (P (P (P (P (P (P (P (S (State.search 9025 11811 97 3) chunk380) D) D) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 363 D) D)) D) D) D) D) D) (E (J 405 D) D)) (E (J 413 D) D)) D) (E (J 433 D) D)) (E (J 443 D) D)) D) D) D) D) (E (J 509 D) D)) (E (J 525 D) D)) D) D) (E (J 583 D) D)) D) D) (E (J 663 D) D)) D) (E (J 735 D) D)) D) D) (E (J 887 D) D)) D) D) (E (J 1141 D) D)) (E (J 1271 D) D)) D) D) D) D) (E (J 3251 D) D)) (E (J 4921 D) D)) D)) D)) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 513 D) D)) D) D) D) D) D) (E (J 601 D) D)) (E (J 621 D) D)) D) (E (J 663 D) D)) (E (J 689 D) D)) D) D) D) D) (E (J 859 D) D)) (E (J 907 D) D)) D) D) (E (J 1099 D) D)) D) D) (E (J 1423 D) D)) D) (E (J 1795 D) D)) D) D) (E (J 3087 D) D)) D) D) (E (J 13809 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk381 : (State.search 9025 11811 83 3).Closed :=
  checkCertificate_sound cert_chunk381 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk382 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 9025 11811 83 3) chunk381) D) (E (J 163 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 745 D) D)) D) D) D) D) D) (E (J 945 D) D)) (E (J 993 D) D)) D) (E (J 1107 D) D)) (E (J 1177 D) D)) D) D) D) D) (E (J 1783 D) D)) (E (J 2001 D) D)) D) D) (E (J 3259 D) D)) D) D) (E (J 9967 D) D)) D)) D)) D) D) (E (J 197 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1755 D) D)) D) D) D) D) D) (E (J 3169 D) D)) D) D) D) D) D) (E (J 32165 D) D))) D)) (E (J 213 (P (P (P (P (P (P (P D (E (J 3739 D) D)) D) (E (J 5297 D) D)) D) D) D) D)) D)) D) (E (J 259 D) D)) D) D) (E (J 417 D) D)) (E (J 541 D) (E (J 639 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk382 : (State.search 9025 11811 59 3).Closed :=
  checkCertificate_sound cert_chunk382 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk383 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 199 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 203 D) D)) (E (J 207 D) D)) D) (E (J 211 D) D)) (E (J 213 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 207 D) D)) (E (J 209 D) D)) D) (E (J 213 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 231 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 215 D) D)) (E (J 217 D) D)) D) (E (J 223 D) D)) (E (J 225 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 245 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) (E (J 225 D) D)) (E (J 227 D) D)) D) (E (J 233 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) D) (E (J 271 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk383 : (State.search 425 558 167 3).Closed :=
  checkCertificate_sound cert_chunk383 _ (by decide +kernel)

end OddValuation17
