import OddValuation17.Certificate030

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk248 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 221 D) D)) (E (J 223 D) D)) D) (E (J 229 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 247 D) (E (J 249 D) D))) (E (J 251 D) (E (J 253 D) D))) D) D) (E (J 265 D) (E (J 267 D) D))) D) D) (E (J 279 D) (E (J 283 D) D))) D) (E (J 291 D) (E (J 295 D) D))) D) D) (E (J 313 D) (E (J 317 D) D))) D) D) (E (J 339 D) (E (J 345 D) D))) (E (J 351 D) (E (J 357 D) D))) D) D) D) D) (E (J 421 D) (E (J 431 D) D))) (E (J 441 D) (E (J 451 D) D))) D) D) (E (J 517 D) (E (J 533 D) D))) D) (E (J 589 D) (E (J 611 D) D))) D) D) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk248 : (State.search 6215 8208 115 2).Closed :=
  checkCertificate_sound cert_chunk248 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk249 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) D) D) D) D) D) (E (J 237 D) D)) (E (J 241 D) D)) D) (E (J 247 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 269 D) (E (J 271 D) D))) (E (J 273 D) (E (J 277 D) D))) D) D) (E (J 289 D) (E (J 291 D) D))) D) D) (E (J 307 D) (E (J 311 D) D))) D) (E (J 323 D) (E (J 325 D) D))) D) D) (E (J 349 D) (E (J 353 D) D))) D) D) (E (J 381 D) (E (J 389 D) D))) (E (J 395 D) (E (J 403 D) D))) D) D) D) D) (E (J 487 D) (E (J 501 D) D))) (E (J 513 D) (E (J 529 D) D))) D) D) (E (J 619 D) (E (J 643 D) D))) D) (E (J 727 D) (E (J 761 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk249 : (State.search 5995 7920 125 2).Closed :=
  checkCertificate_sound cert_chunk249 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk250 : Certificate := (E (P (P (P (P (P (P (P (S (State.search 5995 7920 125 2) chunk249) D) D) D) D) D) (E (J 2463 D) (E (J 3045 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 227 D) D)) D) D) D) D) D) (E (J 243 D) D)) (E (J 245 D) D)) D) (E (J 251 D) D)) (E (J 255 D) D)) D) D) D) D) (E (J 275 D) D)) (E (J 281 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 315 D) D)) D) (E (J 331 D) D)) D) D) (E (J 359 D) D)) D) D) (E (J 395 D) D)) (E (J 409 D) D)) D) D) D) D) (E (J 509 D) D)) (E (J 537 D) D)) D) D) (E (J 653 D) D)) D) (E (J 775 D) D)) D) D) D) D) D) D) (E (J 3099 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk250 : (State.power 55 72 109 1 2).Closed :=
  checkCertificate_sound cert_chunk250 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk251 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 231 D) D)) D) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) (E (J 257 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 283 D) (E (J 285 D) D))) (E (J 287 D) (E (J 289 D) D))) D) D) (E (J 305 D) (E (J 307 D) D))) D) D) (E (J 325 D) (E (J 329 D) D))) D) (E (J 341 D) (E (J 345 D) D))) D) D) (E (J 371 D) (E (J 375 D) D))) D) D) (E (J 409 D) (E (J 415 D) D))) (E (J 423 D) (E (J 431 D) D))) D) D) D) D) (E (J 531 D) (E (J 547 D) D))) (E (J 563 D) (E (J 581 D) D))) D) D) (E (J 693 D) (E (J 721 D) D))) D) (E (J 831 D) (E (J 875 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk251 : (State.search 5885 7776 127 2).Closed :=
  checkCertificate_sound cert_chunk251 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk252 : Certificate := (E (J 109 (P (P (P (P (P (P (P (P (S (State.search 5885 7776 127 2) chunk251) D) D) D) D) D) D) (E (J 4235 D) (E (J 6309 D) D))) D)) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 333 D) D)) D) (E (J 351 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 423 D) D)) (E (J 439 D) D)) D) D) D) D) (E (J 557 D) D)) (E (J 593 D) D)) D) D) (E (J 737 D) D)) D) (E (J 895 D) D)) D) D) D) D) D) D) (E (J 6685 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk252 : (State.power 55 72 107 1 2).Closed :=
  checkCertificate_sound cert_chunk252 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk253 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 55 72 137 3) chunk245) D) D) (S (State.power 55 72 131 1 2) chunk246)) D) (S (State.power 55 72 127 1 2) chunk247)) D) D) D) D) D) D) (E (S (State.search 6215 8208 115 2) chunk248) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 225 D) D)) (E (J 227 D) D)) D) (E (J 233 D) D)) (E (J 235 D) D)) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) D) (E (J 269 D) D)) D) D) (E (J 285 D) D)) D) (E (J 299 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 349 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 435 D) D)) (E (J 457 D) D)) D) D) (E (J 539 D) D)) D) (E (J 617 D) D)) D) D) D) D) D) D) D))) D) (S (State.power 55 72 109 1 2) chunk250)) (S (State.power 55 72 107 1 2) chunk252)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk253 : (State.search 55 72 105 3).Closed :=
  checkCertificate_sound cert_chunk253 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk254 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) (E (J 233 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 275 D) D)) D) (E (J 283 D) D)) (E (J 289 D) (E (J 291 D) D))) D) D) D) D) (E (J 315 D) (E (J 317 D) D))) (E (J 321 D) (E (J 323 D) D))) D) D) (E (J 341 D) (E (J 345 D) D))) D) D) (E (J 367 D) (E (J 373 D) D))) D) (E (J 389 D) (E (J 395 D) D))) D) D) (E (J 427 D) (E (J 435 D) D))) D) D) (E (J 479 D) (E (J 489 D) D))) (E (J 499 D) (E (J 511 D) D))) D) D) D) D) (E (J 657 D) (E (J 681 D) D))) (E (J 707 D) (E (J 733 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk254 : (State.search 5665 7488 137 2).Closed :=
  checkCertificate_sound cert_chunk254 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk255 : Certificate := (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 235 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 279 D) D)) (E (J 283 D) D)) D) (E (J 291 D) D)) (E (J 297 D) D)) D) D) D) D) (E (J 323 D) D)) (E (J 331 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 381 D) D)) D) (E (J 403 D) D)) D) D) (E (J 445 D) D)) D) D) (E (J 501 D) D)) (E (J 525 D) D)) D) D) D) D) (E (J 701 D) D)) (E (J 757 D) D)) D) D) (E (J 1011 D) D)) D) (E (J 1331 D) D)) D) D) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk255 : (State.power 55 72 103 2 2).Closed :=
  checkCertificate_sound cert_chunk255 _ (by decide +kernel)

end OddValuation17
