import OddValuation17.Certificate146

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1176 : Certificate := (P (P (P (P (P (S (State.search 5785 7560 119 3) chunk1175) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 243 D) D)) (E (J 249 D) D)) D) D) (E (J 273 D) D)) D) (E (J 291 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) (E (J 235 D) D)) D) D) D) D) (E (J 265 D) D)) (E (J 271 D) D)) D) D) (E (J 299 D) D)) D) (E (J 321 D) D)) D) D) D) D) D) D) (E (J 467 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1176 : (State.search 5785 7560 109 3).Closed :=
  checkCertificate_sound cert_chunk1176 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1177 : Certificate := (P (P (P (S (State.search 5785 7560 109 3) chunk1176) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 189 D) D)) (E (J 191 D) D)) D) D) (E (J 199 D) D)) D) D) (E (J 207 D) D)) D) (E (J 215 D) D)) D) D) (E (J 225 D) D)) D) D) (E (J 239 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 277 D) D)) (E (J 285 D) D)) D) D) (E (J 315 D) D)) D) (E (J 341 D) D)) D) D) D) D) D) D) (E (J 509 D) D)) D) (E (J 607 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) (E (J 215 D) D)) D) D) (E (J 225 D) D)) D) (E (J 231 D) D)) D) D) (E (J 245 D) D)) D) D) (E (J 261 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 307 D) D)) (E (J 317 D) D)) D) D) (E (J 355 D) D)) D) (E (J 387 D) D)) D) D) D) D) D) D) (E (J 621 D) D)) D) (E (J 777 D) D)) (E (J 897 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1177 : (State.search 5785 7560 103 3).Closed :=
  checkCertificate_sound cert_chunk1177 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1178 : Certificate := (P (P (P (S (State.search 5785 7560 103 3) chunk1177) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) (E (J 199 D) D)) D) D) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 235 D) D)) D) (E (J 243 D) D)) D) D) (E (J 257 D) D)) D) D) (E (J 275 D) D)) (E (J 283 D) D)) D) D) D) D) (E (J 327 D) D)) (E (J 337 D) D)) D) D) (E (J 381 D) D)) D) (E (J 419 D) D)) D) D) D) D) D) D) (E (J 705 D) D)) D) (E (J 913 D) D)) (E (J 1081 D) D)) D) (E (J 1769 D) D)) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 207 D) D)) (E (J 209 D) D)) D) (E (J 215 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 231 D) D)) (E (J 235 D) D)) D) D) (E (J 245 D) D)) D) D) (E (J 259 D) D)) D) (E (J 269 D) D)) D) D) (E (J 287 D) D)) D) D) (E (J 309 D) D)) (E (J 319 D) D)) D) D) D) D) (E (J 377 D) D)) (E (J 391 D) D)) D) D) (E (J 451 D) D)) D) (E (J 505 D) D)) D) D) D) D) D) D) (E (J 987 D) D)) D) (E (J 1449 D) D)) (E (J 1921 D) D)) D) (E (J 6217 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1178 : (State.search 5785 7560 97 3).Closed :=
  checkCertificate_sound cert_chunk1178 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1179 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 167 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 207 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) (E (J 201 D) D)) D) D) D) D) (E (J 221 D) D)) (E (J 227 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1179 : (State.search 5395 7056 131 3).Closed :=
  checkCertificate_sound cert_chunk1179 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1180 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 5395 7056 131 3) chunk1179) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) D) D) (E (J 183 D) D)) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) D) D) (E (J 233 D) D)) (E (J 239 D) D)) D) D) (E (J 261 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 221 D) D)) D) (E (J 229 D) D)) D) D) (E (J 243 D) D)) D) D) (E (J 259 D) D)) (E (J 265 D) D)) D) D) D) D) (E (J 303 D) D)) (E (J 313 D) D)) D) D) (E (J 349 D) D)) D) (E (J 381 D) D)) D) D) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1180 : (State.search 5395 7056 113 3).Closed :=
  checkCertificate_sound cert_chunk1180 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1181 : Certificate := (P (P (P (S (State.search 5395 7056 113 3) chunk1180) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 215 D) D)) (E (J 219 D) D)) D) D) (E (J 227 D) D)) D) D) (E (J 239 D) D)) D) (E (J 247 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 281 D) D)) (E (J 289 D) D)) D) D) D) D) (E (J 335 D) D)) (E (J 347 D) D)) D) D) (E (J 393 D) D)) D) (E (J 435 D) D)) D) D) D) D) D) D) (E (J 749 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) (E (J 203 D) D)) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) (E (J 259 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 369 D) D)) D) D) (E (J 421 D) D)) D) (E (J 469 D) D)) D) D) D) D) D) D) (E (J 859 D) D)) D) (E (J 1187 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1181 : (State.search 5395 7056 107 3).Closed :=
  checkCertificate_sound cert_chunk1181 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1182 : Certificate := (P (P (P (S (State.search 5395 7056 107 3) chunk1181) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 217 D) D)) (E (J 219 D) D)) D) (E (J 225 D) D)) (E (J 227 D) D)) D) D) D) D) (E (J 243 D) D)) (E (J 247 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 273 D) D)) D) (E (J 285 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 331 D) D)) (E (J 341 D) D)) D) D) D) D) (E (J 409 D) D)) (E (J 427 D) D)) D) D) (E (J 497 D) D)) D) (E (J 565 D) D)) D) D) D) D) D) D) (E (J 1243 D) D)) D) (E (J 2075 D) D)) (E (J 3205 D) D)) D) D)) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 213 D) D)) D) D) D) D) D) (E (J 227 D) D)) (E (J 229 D) D)) D) (E (J 235 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 255 D) D)) (E (J 259 D) D)) D) D) (E (J 273 D) D)) D) D) (E (J 289 D) D)) D) (E (J 301 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 353 D) D)) (E (J 365 D) D)) D) D) D) D) (E (J 443 D) D)) (E (J 465 D) D)) D) D) (E (J 549 D) D)) D) (E (J 633 D) D)) D) D) D) D) D) D) (E (J 1629 D) D)) D) (E (J 3429 D) D)) (E (J 8219 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1182 : (State.search 5395 7056 101 3).Closed :=
  checkCertificate_sound cert_chunk1182 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1183 : Certificate := (P (P (P (P (P (S (State.search 5395 7056 101 3) chunk1182) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 233 D) D)) D) D) D) D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) (E (J 259 D) D)) (E (J 263 D) D)) D) D) D) D) (E (J 285 D) D)) (E (J 289 D) D)) D) D) (E (J 307 D) D)) D) D) (E (J 327 D) D)) D) (E (J 343 D) D)) D) D) (E (J 373 D) D)) D) D) (E (J 413 D) D)) (E (J 429 D) D)) D) D) D) D) (E (J 539 D) D)) (E (J 571 D) D)) D) D) (E (J 707 D) D)) D) (E (J 849 D) D)) D) D) D) D) D) D) (E (J 4779 D) D)) D)) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1183 : (State.search 5395 7056 91 3).Closed :=
  checkCertificate_sound cert_chunk1183 _ (by decide +kernel)

end OddValuation17
