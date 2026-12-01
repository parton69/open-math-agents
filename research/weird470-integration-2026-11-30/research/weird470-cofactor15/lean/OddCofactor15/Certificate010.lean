import OddCofactor15.Certificate009
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk80 : Certificate := (P (P (P (P (P (S (State.search 845 1098 73 3) chunk79) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 221 D) D)) D) D) (E (J 239 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) D) (E (J 335 D) D)) D) (E (J 377 D) D)) (E (J 401 D) D)) D) (E (J 471 D) D)) (E (J 517 D) D)) D) (E (J 653 D) D)) D) D) D) (E (J 1629 D) D)) D) D)) D)) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 263 D) D)) (E (J 271 D) D)) D) D) (E (J 297 D) D)) D) (E (J 321 D) D)) D) D) D) D) D) D) (E (J 465 D) D)) D) (E (J 547 D) D)) (E (J 603 D) D)) D) (E (J 771 D) D)) (E (J 903 D) D)) D) (E (J 1425 D) D)) D) D) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk80 : (State.search 845 1098 63 3).Closed :=
  checkCertificate_sound cert_chunk80 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk81 : Certificate := (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 845 1098 63 3) chunk80) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 427 D) D)) (E (J 445 D) D)) D) D) (E (J 523 D) D)) D) (E (J 599 D) D)) D) D) D) D) D) D) (E (J 1425 D) D)) D) (E (J 2631 D) D)) (E (J 4757 D) D)) D)) D)) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 555 D) D)) (E (J 591 D) D)) D) D) (E (J 735 D) D)) D) (E (J 891 D) D)) D) D) D) D) D) D) (E (J 6435 D) D))) D)) D) D) (E (J 139 (P (P (P (P (P (P D (E (J 2081 D) D)) (E (J 2551 D) D)) D) D) D) D)) D)) D) D) (E (J 211 D) D)) D) (E (J 357 D) (E (J 441 D) D))) (E (J 595 D) (E (J 911 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk81 : (State.search 845 1098 15 3).Closed :=
  checkCertificate_sound cert_chunk81 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk82 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 169 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 175 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 191 D) D)) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) (E (J 223 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) D) D) (E (J 255 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk82 : (State.search 55 72 137 3).Closed :=
  checkCertificate_sound cert_chunk82 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk83 : Certificate := (P (P (P (P (P (S (State.search 55 72 137 3) chunk82) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 191 D) D)) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 209 D) D)) D) (E (J 215 D) D)) D) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 279 D) D)) (E (J 287 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 219 D) D)) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 255 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 299 D) D)) (E (J 309 D) D)) D) D) (E (J 345 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk83 : (State.search 55 72 127 3).Closed :=
  checkCertificate_sound cert_chunk83 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk84 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 55 72 127 3) chunk83) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 221 D) D)) (E (J 223 D) D)) D) (E (J 229 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 279 D) D)) D) (E (J 291 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 421 D) D)) (E (J 441 D) D)) D) D) (E (J 517 D) D)) D) (E (J 589 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) D) D) D) D) D) (E (J 237 D) D)) (E (J 241 D) D)) D) (E (J 247 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 307 D) D)) D) (E (J 323 D) D)) D) D) (E (J 349 D) D)) D) D) (E (J 381 D) D)) (E (J 395 D) D)) D) D) D) D) (E (J 487 D) D)) (E (J 513 D) D)) D) D) (E (J 619 D) D)) D) (E (J 727 D) D)) D) D) D) D) D) D) (E (J 2461 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk84 : (State.search 55 72 109 3).Closed :=
  checkCertificate_sound cert_chunk84 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk85 : Certificate := (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) (E (J 233 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 275 D) D)) D) (E (J 283 D) D)) (E (J 289 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 321 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 389 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 479 D) D)) (E (J 499 D) D)) D) D) D) D) (E (J 657 D) D)) (E (J 707 D) D)) D) D) (E (J 923 D) D)) D) (E (J 1185 D) D)) D) D) D) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk85 : (State.power 55 72 103 1 2).Closed :=
  checkCertificate_sound cert_chunk85 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk86 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 237 D) D)) D) (E (J 241 D) D)) (E (J 243 D) D)) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) (E (J 299 D) D)) (E (J 305 D) D)) D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 395 D) D)) D) (E (J 419 D) D)) D) D) (E (J 465 D) D)) D) D) (E (J 527 D) D)) (E (J 553 D) D)) D) D) D) D) (E (J 753 D) D)) (E (J 817 D) D)) D) D) (E (J 1121 D) D)) D) (E (J 1529 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk86 : (State.search 5555 7344 119 2).Closed :=
  checkCertificate_sound cert_chunk86 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk87 : Certificate := (P (P (P (P (P (S (State.search 55 72 109 3) chunk84) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 231 D) D)) D) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) (E (J 257 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 325 D) D)) D) (E (J 341 D) D)) D) D) (E (J 371 D) D)) D) D) (E (J 409 D) D)) (E (J 423 D) D)) D) D) D) D) (E (J 531 D) D)) (E (J 563 D) D)) D) D) (E (J 693 D) D)) D) (E (J 831 D) D)) D) D) D) D) D) D) (E (J 4233 D) D)) D)) D)) D) (S (State.power 55 72 103 1 2) chunk85)) (E (J 117 (S (State.search 5555 7344 119 2) chunk86)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk87 : (State.search 55 72 99 3).Closed :=
  checkCertificate_sound cert_chunk87 _ (by decide +kernel)

end OddCofactor15
